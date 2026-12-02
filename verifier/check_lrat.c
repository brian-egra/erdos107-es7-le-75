/*
 * check_lrat.c — Hardened, zero-dependency, ISO C11 pure-RUP LRAT proof checker.
 *
 * Verifies unsatisfiability of a DIMACS CNF formula from a plain-text LRAT proof:
 *   1. Strict DIMACS CNF parsing: exactly one valid `p cnf <nvars> <nclauses>`
 *      header before clauses, exact clause count match, literals strictly within
 *      [-nvars, nvars], no empty input clauses, no embedded NUL bytes, no
 *      unterminated clause at EOF.
 *   2. Strict pure-RUP LRAT verification (rat_steps == 0 enforced):
 *        - Strictly rejects any negative hint clause ID (RAT steps forbidden).
 *        - Strictly rejects out-of-range variables (|lit| > nvars).
 *        - Strictly enforces increasing clause IDs > nclauses and bounded table growth.
 *        - Strictly enforces active-only deletion and active-only RUP hint references.
 *        - Strictly requires 0-terminators with no trailing garbage on every line.
 *        - Strictly verifies every RUP hint is either satisfied, unit (propagated),
 *          or falsified (conflict), and requires conflict on every non-tautological
 *          addition step.
 *   3. Strictly requires explicit derivation of the empty clause before EOF.
 *   4. Zero assert() calls (100% -DNDEBUG-immune).
 *
 * Build:
 *   cc -std=c11 -O3 -Wall -Wextra -Werror -Wconversion -Wshadow -DNDEBUG \
 *      verifier/check_lrat.c -o verifier/check_lrat
 *
 * Usage:
 *   ./verifier/check_lrat <formula.cnf> <proof.lrat>
 */

#include <ctype.h>
#include <errno.h>
#include <inttypes.h>
#include <limits.h>
#include <stdbool.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#define MAX_NVARS      50000000LL
#define MAX_NCLAUSES  200000000LL
#define MAX_CLAUSE_ID 300000000ULL
#define MAX_LINE_BYTES (64ULL * 1024ULL * 1024ULL)

static void die(const char *msg, uint64_t line_no) {
    if (line_no > 0) {
        fprintf(stderr, "LRAT VERIFICATION FAILED (line %" PRIu64 "): %s\n", line_no, msg);
    } else {
        fprintf(stderr, "LRAT VERIFICATION FAILED: %s\n", msg);
    }
    exit(1);
}

static void *xmalloc(size_t n) {
    void *p = malloc(n > 0 ? n : 1);
    if (!p) die("out of memory", 0);
    return p;
}

static void *xcalloc(size_t count, size_t size) {
    if (count > 0 && size > SIZE_MAX / count) die("allocation size overflow", 0);
    void *p = calloc(count > 0 ? count : 1, size > 0 ? size : 1);
    if (!p) die("out of memory", 0);
    return p;
}

static void *xrealloc(void *ptr, size_t n) {
    void *p = realloc(ptr, n > 0 ? n : 1);
    if (!p) die("out of memory", 0);
    return p;
}

typedef struct {
    char *data;
    size_t cap;
} LineBuf;

/*
 * Read one line into lb. Returns:
 *   1 if a line was read (out_len set to bytes excluding trailing '\n'/'\r'),
 *   0 on clean EOF with no bytes read.
 * Terminates on I/O error, embedded NUL byte, or line exceeding MAX_LINE_BYTES.
 */
static int read_line(FILE *fp, LineBuf *lb, size_t *out_len, uint64_t line_no) {
    size_t len = 0;
    int ch;
    while ((ch = getc(fp)) != EOF) {
        if (ch == '\0') die("embedded NUL byte in input", line_no);
        if (ch == '\n') break;
        if (len + 2 > lb->cap) {
            size_t ncap = lb->cap ? lb->cap * 2 : 4096;
            if (ncap > MAX_LINE_BYTES) die("input line exceeds maximum length", line_no);
            lb->data = (char *)xrealloc(lb->data, ncap);
            lb->cap = ncap;
        }
        lb->data[len++] = (char)ch;
    }
    if (ferror(fp)) die("file read error", line_no);
    if (ch == EOF && len == 0) return 0;
    if (len > 0 && lb->data[len - 1] == '\r') len--;
    if (lb->cap == 0) {
        lb->cap = 4096;
        lb->data = (char *)xmalloc(lb->cap);
    }
    lb->data[len] = '\0';
    *out_len = len;
    return 1;
}

static const char *skip_ws(const char *p) {
    while (*p == ' ' || *p == '\t' || *p == '\r') p++;
    return p;
}

/*
 * Parse strict signed base-10 64-bit integer token delimited by whitespace or NUL.
 * Rejects leading '+', non-digits, and 64-bit overflow.
 */
static bool next_i64(const char **pp, int64_t *out) {
    const char *p = skip_ws(*pp);
    if (*p == '\0') return false;

    bool neg = false;
    if (*p == '-') {
        neg = true;
        p++;
    }
    if (!isdigit((unsigned char)*p)) return false;

    uint64_t acc = 0;
    uint64_t limit = neg ? ((uint64_t)INT64_MAX + 1ULL) : (uint64_t)INT64_MAX;
    while (isdigit((unsigned char)*p)) {
        uint64_t d = (uint64_t)(*p - '0');
        if (acc > (limit - d) / 10ULL) return false;
        acc = acc * 10ULL + d;
        p++;
    }
    if (*p != '\0' && *p != ' ' && *p != '\t' && *p != '\r') return false;

    if (neg) {
        if (acc == (uint64_t)INT64_MAX + 1ULL) {
            *out = INT64_MIN;
        } else {
            *out = -(int64_t)acc;
        }
    } else {
        *out = (int64_t)acc;
    }
    *pp = p;
    return true;
}

typedef struct {
    int32_t **lits;
    uint32_t *len;
    uint8_t  *active;
    size_t    cap;
    size_t    size; /* 1 + highest allocated clause ID */
} ClauseDB;

static void db_init(ClauseDB *db, size_t init_cap) {
    if (init_cap < 16) init_cap = 16;
    db->lits   = (int32_t **)xcalloc(init_cap, sizeof(int32_t *));
    db->len    = (uint32_t *)xcalloc(init_cap, sizeof(uint32_t));
    db->active = (uint8_t  *)xcalloc(init_cap, sizeof(uint8_t));
    db->cap    = init_cap;
    db->size   = 1; /* clause IDs are 1-indexed */
}

static void db_ensure(ClauseDB *db, size_t need_id) {
    if (need_id < db->cap) return;
    size_t ncap = db->cap;
    while (ncap <= need_id) {
        if (ncap > SIZE_MAX / 2) die("clause table capacity overflow", 0);
        ncap *= 2;
    }
    if (ncap > (size_t)MAX_CLAUSE_ID + 2) ncap = (size_t)MAX_CLAUSE_ID + 2;
    if (need_id >= ncap) die("clause ID exceeds maximum supported ID", 0);

    size_t old_cap = db->cap;
    db->lits   = (int32_t **)xrealloc(db->lits,   ncap * sizeof(int32_t *));
    db->len    = (uint32_t *)xrealloc(db->len,    ncap * sizeof(uint32_t));
    db->active = (uint8_t  *)xrealloc(db->active, ncap * sizeof(uint8_t));
    memset(db->lits + old_cap,   0, (ncap - old_cap) * sizeof(int32_t *));
    memset(db->len + old_cap,    0, (ncap - old_cap) * sizeof(uint32_t));
    memset(db->active + old_cap, 0, (ncap - old_cap) * sizeof(uint8_t));
    db->cap = ncap;
}

static void db_store(ClauseDB *db, size_t id, const int32_t *buf, uint32_t clen) {
    db_ensure(db, id);
    if (db->active[id] || db->lits[id] != NULL) {
        die("duplicate clause ID assignment", 0);
    }
    if (clen > 0) {
        int32_t *copy = (int32_t *)xmalloc((size_t)clen * sizeof(int32_t));
        memcpy(copy, buf, (size_t)clen * sizeof(int32_t));
        db->lits[id] = copy;
    } else {
        db->lits[id] = NULL;
    }
    db->len[id] = clen;
    db->active[id] = 1;
    if (id + 1 > db->size) db->size = id + 1;
}

static void db_free(ClauseDB *db) {
    for (size_t i = 0; i < db->size; i++) {
        free(db->lits[i]);
    }
    free(db->lits);
    free(db->len);
    free(db->active);
}

typedef struct {
    int32_t *data;
    size_t   len;
    size_t   cap;
} IntVec;

static void iv_push(IntVec *v, int32_t x) {
    if (v->len == v->cap) {
        size_t ncap = v->cap ? v->cap * 2 : 64;
        if (ncap > SIZE_MAX / sizeof(int32_t)) die("vector overflow", 0);
        v->data = (int32_t *)xrealloc(v->data, ncap * sizeof(int32_t));
        v->cap = ncap;
    }
    v->data[v->len++] = x;
}

typedef struct {
    uint64_t *data;
    size_t    len;
    size_t    cap;
} U64Vec;

static void uv_push(U64Vec *v, uint64_t x) {
    if (v->len == v->cap) {
        size_t ncap = v->cap ? v->cap * 2 : 64;
        if (ncap > SIZE_MAX / sizeof(uint64_t)) die("hint vector overflow", 0);
        v->data = (uint64_t *)xrealloc(v->data, ncap * sizeof(uint64_t));
        v->cap = ncap;
    }
    v->data[v->len++] = x;
}

static inline int lit_val(const uint8_t *val, int32_t lit) {
    uint32_t var = (lit > 0) ? (uint32_t)lit : (uint32_t)(-(int64_t)lit);
    uint8_t v = val[var];
    if (v == 0) return 0;
    if (lit > 0) return (v == 1) ? 1 : -1;
    return (v == 2) ? 1 : -1;
}

static inline void assign_lit(uint8_t *val, uint32_t *trail, size_t *trail_len, int32_t lit) {
    uint32_t var = (lit > 0) ? (uint32_t)lit : (uint32_t)(-(int64_t)lit);
    uint8_t want = (lit > 0) ? 1U : 2U;
    if (val[var] == 0) {
        val[var] = want;
        trail[(*trail_len)++] = var;
    }
}

static inline void clear_trail(uint8_t *val, const uint32_t *trail, size_t *trail_len) {
    while (*trail_len > 0) {
        uint32_t var = trail[--(*trail_len)];
        val[var] = 0;
    }
}

int main(int argc, char **argv) {
    if (argc != 3) {
        fprintf(stderr, "Usage: %s <formula.cnf> <proof.lrat>\n", argc > 0 ? argv[0] : "check_lrat");
        return 2;
    }
    const char *cnf_path  = argv[1];
    const char *lrat_path = argv[2];

    FILE *fcnf = fopen(cnf_path, "rb");
    if (!fcnf) die("cannot open CNF file", 0);
    setvbuf(fcnf, NULL, _IOFBF, 1 << 16);

    LineBuf lb = {NULL, 0};
    size_t line_len = 0;
    uint64_t line_no = 0;

    bool got_header = false;
    int64_t nvars = 0;
    int64_t nclauses = 0;
    ClauseDB db;
    memset(&db, 0, sizeof(db));
    IntVec cur = {NULL, 0, 0};
    uint64_t parsed_clauses = 0;

    while (read_line(fcnf, &lb, &line_len, ++line_no)) {
        const char *p = skip_ws(lb.data);
        if (*p == '\0') continue;
        if (*p == 'c' && (p[1] == '\0' || p[1] == ' ' || p[1] == '\t')) continue;

        if (*p == 'p') {
            if (got_header) die("duplicate p cnf header in CNF", line_no);
            if (!(p[1] == ' ' || p[1] == '\t')) die("malformed p header in CNF", line_no);
            p = skip_ws(p + 1);
            if (strncmp(p, "cnf", 3) != 0 || !(p[3] == ' ' || p[3] == '\t')) {
                die("expected 'p cnf <vars> <clauses>' header", line_no);
            }
            p += 3;
            if (!next_i64(&p, &nvars) || !next_i64(&p, &nclauses)) {
                die("invalid variable or clause count in p cnf header", line_no);
            }
            p = skip_ws(p);
            if (*p != '\0') die("trailing tokens on p cnf header", line_no);
            if (nvars <= 0 || nvars > MAX_NVARS || nclauses <= 0 || nclauses > MAX_NCLAUSES) {
                die("nvars or nclauses out of valid range", line_no);
            }
            got_header = true;
            size_t init_cap = (size_t)nclauses * 2 + 1024;
            if (init_cap > (size_t)MAX_CLAUSE_ID + 2) init_cap = (size_t)MAX_CLAUSE_ID + 2;
            db_init(&db, init_cap);
            continue;
        }

        if (!got_header) die("clause data encountered before p cnf header", line_no);

        while (true) {
            p = skip_ws(p);
            if (*p == '\0') break;
            int64_t lit64 = 0;
            if (!next_i64(&p, &lit64)) die("malformed integer literal in CNF", line_no);
            if (lit64 == 0) {
                if (cur.len == 0) die("empty clause in input CNF", line_no);
                if (parsed_clauses >= (uint64_t)nclauses) {
                    die("input CNF contains more clauses than declared in header", line_no);
                }
                if (cur.len > UINT32_MAX) die("clause length overflow", line_no);
                parsed_clauses++;
                db_store(&db, (size_t)parsed_clauses, cur.data, (uint32_t)cur.len);
                cur.len = 0;
            } else {
                if (lit64 == INT64_MIN) die("literal overflow in CNF", line_no);
                int64_t av = (lit64 > 0) ? lit64 : -lit64;
                if (av > nvars) die("CNF literal variable exceeds nvars", line_no);
                iv_push(&cur, (int32_t)lit64);
            }
        }
    }
    fclose(fcnf);

    if (!got_header) die("missing p cnf header in CNF", 0);
    if (cur.len != 0) die("unterminated clause at end of CNF", line_no);
    if (parsed_clauses != (uint64_t)nclauses) {
        die("CNF clause count does not match p cnf header", 0);
    }

    uint8_t  *val   = (uint8_t  *)xcalloc((size_t)nvars + 1, sizeof(uint8_t));
    uint32_t *trail = (uint32_t *)xmalloc(((size_t)nvars + 1) * sizeof(uint32_t));
    size_t trail_len = 0;

    FILE *flrat = fopen(lrat_path, "rb");
    if (!flrat) die("cannot open LRAT file", 0);
    setvbuf(flrat, NULL, _IOFBF, 1 << 16);

    U64Vec hints = {NULL, 0, 0};
    uint64_t n_add = 0;
    uint64_t n_del = 0;
    bool derived_empty = false;
    uint64_t lrat_line_no = 0;

    while (read_line(flrat, &lb, &line_len, ++lrat_line_no)) {
        const char *p = skip_ws(lb.data);
        if (*p == '\0') continue;
        if (*p == 'c' && (p[1] == '\0' || p[1] == ' ' || p[1] == '\t')) continue;

        if (derived_empty) {
            die("non-comment proof lines after empty clause derivation", lrat_line_no);
        }

        int64_t step_id64 = 0;
        if (!next_i64(&p, &step_id64) || step_id64 <= 0) {
            die("invalid or non-positive LRAT step ID", lrat_line_no);
        }
        uint64_t step_id = (uint64_t)step_id64;
        if (step_id > MAX_CLAUSE_ID) {
            die("LRAT step ID exceeds MAX_CLAUSE_ID", lrat_line_no);
        }

        p = skip_ws(p);
        if (*p == '\0') die("truncated LRAT line", lrat_line_no);

        /* Deletion line: <id> d <cid1> <cid2> ... 0 */
        if (*p == 'd' && (p[1] == ' ' || p[1] == '\t')) {
            p = skip_ws(p + 1);
            bool saw_zero = false;
            while (true) {
                int64_t did64 = 0;
                if (!next_i64(&p, &did64)) die("missing 0 terminator or malformed ID in deletion line", lrat_line_no);
                if (did64 == 0) {
                    saw_zero = true;
                    break;
                }
                if (did64 < 0 || (uint64_t)did64 >= db.size || !db.active[(size_t)did64]) {
                    die("deletion references invalid or inactive clause ID", lrat_line_no);
                }
                size_t did = (size_t)did64;
                db.active[did] = 0;
                free(db.lits[did]);
                db.lits[did] = NULL;
                db.len[did] = 0;
                n_del++;
            }
            p = skip_ws(p);
            if (!saw_zero || *p != '\0') die("trailing tokens after 0 in deletion line", lrat_line_no);
            continue;
        }

        /* Clause addition line: <id> <lits...> 0 <positive_hints...> 0 */
        if (step_id < (uint64_t)db.size) {
            die("non-increasing LRAT clause ID", lrat_line_no);
        }

        cur.len = 0;
        bool saw_cl_zero = false;
        while (true) {
            int64_t lit64 = 0;
            if (!next_i64(&p, &lit64)) die("malformed literal or missing 0 terminator in clause addition", lrat_line_no);
            if (lit64 == 0) {
                saw_cl_zero = true;
                break;
            }
            if (lit64 == INT64_MIN) die("literal overflow in LRAT clause", lrat_line_no);
            int64_t av = (lit64 > 0) ? lit64 : -lit64;
            if (av > nvars) die("LRAT clause literal exceeds CNF nvars (extension variables disallowed)", lrat_line_no);
            iv_push(&cur, (int32_t)lit64);
        }
        if (!saw_cl_zero) die("missing 0 terminator after LRAT clause literals", lrat_line_no);

        hints.len = 0;
        bool saw_hint_zero = false;
        while (true) {
            int64_t h64 = 0;
            if (!next_i64(&p, &h64)) die("malformed hint or missing 0 terminator in LRAT hints", lrat_line_no);
            if (h64 == 0) {
                saw_hint_zero = true;
                break;
            }
            if (h64 < 0) {
                die("negative hint ID encountered: RAT steps are strictly forbidden (pure-RUP required)", lrat_line_no);
            }
            uv_push(&hints, (uint64_t)h64);
        }
        p = skip_ws(p);
        if (!saw_hint_zero || *p != '\0') die("trailing tokens after 0 in LRAT hints", lrat_line_no);

        /* Pure-RUP verification: assume negation of all literals in new clause */
        bool tautology = false;
        for (size_t i = 0; i < cur.len; i++) {
            int32_t neg_l = -cur.data[i];
            int lv = lit_val(val, neg_l);
            if (lv == -1) {
                tautology = true;
                break;
            }
            if (lv == 0) {
                assign_lit(val, trail, &trail_len, neg_l);
            }
        }

        if (!tautology) {
            bool conflict = false;
            for (size_t hi = 0; hi < hints.len; hi++) {
                uint64_t cid64 = hints.data[hi];
                if (cid64 == 0 || cid64 >= (uint64_t)db.size || !db.active[(size_t)cid64]) {
                    clear_trail(val, trail, &trail_len);
                    die("RUP hint references invalid or inactive clause ID", lrat_line_no);
                }
                const int32_t *cl = db.lits[(size_t)cid64];
                uint32_t clen = db.len[(size_t)cid64];
                int32_t unit = 0;
                int unass = 0;
                bool sat = false;
                for (uint32_t j = 0; j < clen; j++) {
                    int32_t clit = cl[j];
                    int lv = lit_val(val, clit);
                    if (lv == 1) {
                        sat = true;
                        break;
                    }
                    if (lv == 0) {
                        if (unass == 0) {
                            unit = clit;
                            unass = 1;
                        } else if (clit != unit) {
                            unass = 2;
                            break;
                        }
                    }
                }
                if (sat) continue;
                if (unass == 0) {
                    conflict = true;
                    break;
                }
                if (unass == 1) {
                    assign_lit(val, trail, &trail_len, unit);
                } else {
                    clear_trail(val, trail, &trail_len);
                    die("RUP hint clause is neither unit nor falsified under current trail", lrat_line_no);
                }
            }
            if (!conflict) {
                clear_trail(val, trail, &trail_len);
                die("RUP unit propagation failed to derive a conflict", lrat_line_no);
            }
        }

        clear_trail(val, trail, &trail_len);

        if (cur.len > UINT32_MAX) die("LRAT clause length overflow", lrat_line_no);
        db_store(&db, (size_t)step_id, cur.data, (uint32_t)cur.len);
        n_add++;

        if (cur.len == 0) {
            derived_empty = true;
        }
    }
    fclose(flrat);

    if (!derived_empty) die("LRAT proof reached EOF without deriving the empty clause", 0);

    printf("VERIFIED UNSAT (PURE-RUP): cnf=%s lrat=%s | vars=%" PRId64 " clauses=%" PRId64
           " additions=%" PRIu64 " deletions=%" PRIu64 " rat_steps=0\n",
           cnf_path, lrat_path, nvars, nclauses, n_add, n_del);

    free(hints.data);
    free(cur.data);
    free(trail);
    free(val);
    free(lb.data);
    db_free(&db);
    return 0;
}
