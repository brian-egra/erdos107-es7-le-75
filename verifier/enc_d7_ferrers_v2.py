#!/usr/bin/env python3
r"""
Exact 41-State Ferrers Down-Set SAT Encoder for Sharp D_7 <= 26.

For any D_7-admissible planar set R of exact cardinality target_N = 27
(by heredity of D_7-admissibility, refuting exact size 27 refutes all sizes >= 27):
  1. First point p_0 has state 0 = (0,0,0), with Q^-(p_0, v) = 1 for all v > p_0.
  2. Optional exact 3-way partition `--p1=k` for k in {1, 2, 3} specifies the state
     of the unique second point p_1 in {(1,0,0), (1,1,0), (1,1,1)}, with Q^-(p_1, v) <= 2.
  3. Optional `--e-mask=m` pins the 6 height-5 right-root states (5,5,0)..(5,5,5).
     When m = 63, all 6 right roots form a 6-cup, so no u < e_1 forms a 3-cup with (e_1, e_2),
     and for exact size |R| = 27, |R_{<=4}| = 27 - 6 = 21 <= 24.
  4. Optional `--append-unit=L` appends exact propositional binary-split unit clauses
     on state activation variables A[k] (DIMACS variable k + 1).
"""
import sys
import time


def _check(cond, msg="internal invariant violated"):
    if not cond:
        raise ValueError(msg)


class CNF:
    def __init__(self):
        self.nvars = 0
        self.clauses = []

    def new_var(self):
        self.nvars += 1
        return self.nvars

    def add(self, *lits):
        self.clauses.append(lits)

    def write(self, path):
        with open(path, "w") as f:
            f.write(f"p cnf {self.nvars} {len(self.clauses)}\n")
            for cl in self.clauses:
                f.write(" ".join(map(str, cl)) + " 0\n")


def add_at_least_k(cnf, lits, k):
    """Sinz sequential counter encoding sum(lits) >= k (equivalently sum(!lits) <= n - k)."""
    n = len(lits)
    if k <= 0:
        return
    if k > n:
        cnf.add()
        return
    m = n - k
    xlits = [-l for l in lits]
    if m == 0:
        for x in xlits:
            cnf.add(-x)
        return
    s = [[cnf.new_var() for _ in range(m)] for _ in range(n - 1)]
    cnf.add(-xlits[0], s[0][0])
    for j in range(1, m):
        cnf.add(-s[0][j])
    for i in range(1, n - 1):
        cnf.add(-xlits[i], s[i][0])
        cnf.add(-s[i - 1][0], s[i][0])
        for j in range(1, m):
            cnf.add(-xlits[i], -s[i - 1][j - 1], s[i][j])
            cnf.add(-s[i - 1][j], s[i][j])
        cnf.add(-xlits[i], -s[i - 1][m - 1])
    cnf.add(-xlits[n - 1], -s[n - 2][m - 1])


def build_d7_ferrers(
    target_N,
    out_path,
    use_m756=False,
    add_packets=True,
    add_7gons=True,
    force_e_mask=None,
    force_p1=None,
    append_units=(),
):
    t0 = time.time()
    states = []
    for h1 in range(6):
        for h2 in range(h1 + 1):
            for h3 in range(h2 + 1):
                if h1 == 5 and h2 <= 4:
                    continue
                states.append((h1, h2, h3))
    S = len(states)
    _check(S == 41, f"expected 41 states, got {S}")
    _check(
        states[0] == (0, 0, 0)
        and states[1] == (1, 0, 0)
        and states[2] == (1, 1, 0)
        and states[3] == (1, 1, 1),
        "unexpected initial state ordering",
    )
    if force_p1 is not None:
        _check(force_p1 in (1, 2, 3), f"invalid force_p1={force_p1}")

    sc = [{(c + 1, r) for c, ht in enumerate(h) for r in range(1, ht + 1)} for h in states]

    max_corners = []
    for h in states:
        mc = []
        for c in range(1, 4):
            ht = h[c - 1]
            if ht == 0:
                continue
            if c == 3 or h[c] < ht:
                mc.append((c, ht))
        max_corners.append(mc)

    Delta = [[[] for _ in range(S)] for _ in range(S)]
    for i in range(S):
        for j in range(S):
            if i == j:
                continue
            d = set(sc[j] - sc[i])
            d.discard((1, 5))
            if i == 0:
                d = {x for x in d if x[1] == 1}
            if force_p1 is not None and i == force_p1:
                d = {x for x in d if x[1] <= 2}
            if states[i][0] >= 4:
                d = {x for x in d if x[0] >= 2}
            if states[i][0] == 5:
                d = {x for x in d if x[0] == 3}
            if states[j] == (5, 5, 5):
                d = {x for x in d if x[0] == 3}
            Delta[i][j] = sorted(d)

    forced_lt = [[(i != j and sc[i].issubset(sc[j])) for j in range(S)] for i in range(S)]
    if force_p1 is not None:
        for a in range(force_p1 + 1):
            for j in range(force_p1 + 1, S):
                forced_lt[a][j] = True
                forced_lt[j][a] = False
        for i in range(S):
            for j in range(S):
                if forced_lt[i][j]:
                    for k in range(S):
                        if forced_lt[j][k]:
                            _check(forced_lt[i][k], f"transitivity failure {i}<{j}<{k}")

    cnf = CNF()

    # 1. Activation variables A[0..40] (DIMACS variables 1..41)
    A = [cnf.new_var() for _ in range(S)]
    cnf.add(A[0])
    if force_p1 is not None:
        for j in range(1, force_p1):
            cnf.add(-A[j])
        cnf.add(A[force_p1])
    else:
        cnf.add(A[1], A[2], A[3])

    e_states = [i for i, h in enumerate(states) if h[0] == 5]
    if force_e_mask is not None:
        for bit, idx in enumerate(e_states):
            if (force_e_mask >> bit) & 1:
                cnf.add(A[idx])
            else:
                cnf.add(-A[idx])

    # 2. Order variables O(i, j)
    O_var = {}
    for i in range(S):
        for j in range(i + 1, S):
            if not forced_lt[i][j] and not forced_lt[j][i]:
                O_var[(i, j)] = cnf.new_var()

    def o_status(i, j):
        if i == j:
            return ("F", 0)
        if forced_lt[i][j]:
            return ("T", 0)
        if forced_lt[j][i]:
            return ("F", 0)
        if i < j:
            return ("V", O_var[(i, j)])
        return ("V", -O_var[(j, i)])

    for i in range(S):
        for j in range(S):
            if i == j:
                continue
            s_ij, l_ij = o_status(i, j)
            if s_ij == "F":
                continue
            for k in range(S):
                if k == i or k == j:
                    continue
                s_jk, l_jk = o_status(j, k)
                if s_jk == "F":
                    continue
                s_ik, l_ik = o_status(i, k)
                if s_ik == "T":
                    continue
                cl = []
                if s_ij == "V":
                    cl.append(-l_ij)
                if s_jk == "V":
                    cl.append(-l_jk)
                if s_ik == "V":
                    cl.append(l_ik)
                _check(len(cl) > 0, "empty transitivity clause")
                cnf.add(*cl)

    # 3. Active ordered pairs G[(i, j)] <-> A[i] & A[j] & O(i, j)
    G = {}
    for i in range(S):
        for j in range(S):
            if i == j:
                continue
            st, lit = o_status(i, j)
            if st == "F":
                continue
            if not Delta[i][j]:
                cl = [-A[i], -A[j]]
                if st == "V":
                    cl.append(-lit)
                cnf.add(*cl)
                continue
            g = cnf.new_var()
            G[(i, j)] = g
            cnf.add(-g, A[i])
            cnf.add(-g, A[j])
            if st == "V":
                cnf.add(-g, lit)
                cnf.add(-A[i], -A[j], -lit, g)
            else:
                cnf.add(-A[i], -A[j], g)

    # 4. Pair labels L[(i, j, z)]
    L = {}
    L_by_col = {}
    L_by_row = {}
    for (i, j), g in G.items():
        dz = Delta[i][j]
        vars_ij = []
        for z in dz:
            v = cnf.new_var()
            L[(i, j, z)] = v
            vars_ij.append(v)
            cnf.add(-v, g)
            L_by_col.setdefault((i, j, z[0]), []).append(v)
            L_by_row.setdefault((i, j, z[1]), []).append(v)
        cnf.add(-g, *vars_ij)
        for a in range(len(vars_ij)):
            for b in range(a + 1, len(vars_ij)):
                cnf.add(-vars_ij[a], -vars_ij[b])

    col_is = {}
    row_is = {}
    for (i, j, c), lvs in L_by_col.items():
        if len(lvs) == 1:
            col_is[(i, j, c)] = lvs[0]
        else:
            v = cnf.new_var()
            col_is[(i, j, c)] = v
            cnf.add(-v, *lvs)
            for lv in lvs:
                cnf.add(-lv, v)
    for (i, j, r), lvs in L_by_row.items():
        if len(lvs) == 1:
            row_is[(i, j, r)] = lvs[0]
        else:
            v = cnf.new_var()
            row_is[(i, j, r)] = v
            cnf.add(-v, *lvs)
            for lv in lvs:
                cnf.add(-lv, v)

    # 5. Corner attainment
    for j in range(1, S):
        for z in max_corners[j]:
            cands = [L[(i, j, z)] for i in range(S) if (i, j, z) in L]
            cnf.add(-A[j], *cands)

    # 6. Triple orientation variables chi
    chi = {}

    def get_chi(i, j, k):
        key = tuple(sorted((i, j, k)))
        if key not in chi:
            chi[key] = cnf.new_var()
        return chi[key]

    valid_triples = []
    out_G = [[] for _ in range(S)]
    in_G = [[] for _ in range(S)]
    for i, j in G:
        out_G[i].append(j)
        in_G[j].append(i)

    for p in range(S):
        for q in out_G[p]:
            for r in out_G[q]:
                if (p, r) in G:
                    valid_triples.append((p, q, r))
                    c_var = get_chi(p, q, r)
                    for r1 in range(1, 6):
                        v1 = row_is.get((p, q, r1))
                        if v1 is None:
                            continue
                        for r2 in range(1, r1 + 1):
                            v2 = row_is.get((q, r, r2))
                            if v2 is None:
                                continue
                            cnf.add(-v1, -v2, -c_var)
                    for c1 in range(1, 4):
                        v1 = col_is.get((p, q, c1))
                        if v1 is None:
                            continue
                        for c2 in range(1, c1 + 1):
                            v2 = col_is.get((q, r, c2))
                            if v2 is None:
                                continue
                            cnf.add(-v1, -v2, c_var)

    # 7. Exact backward cup attainment (row r >= 2)
    for (i, j, r), v_ij in row_is.items():
        if r < 2:
            continue
        wits = []
        for t in in_G[i]:
            if (t, j) not in G:
                continue
            v_ti = row_is.get((t, i, r - 1))
            if v_ti is None:
                continue
            w = cnf.new_var()
            wits.append(w)
            cnf.add(-w, v_ti)
            cnf.add(-w, get_chi(t, i, j))
        cnf.add(-v_ij, *wits)

    # 8. Exact forward cap attainment (col c in {1, 2})
    for (i, j, c), v_ij in col_is.items():
        if c == 3:
            continue
        wits = []
        for k in out_G[j]:
            if (i, k) not in G:
                continue
            v_jk = col_is.get((j, k, c + 1))
            if v_jk is None:
                continue
            w = cnf.new_var()
            wits.append(w)
            cnf.add(-w, v_jk)
            cnf.add(-w, -get_chi(i, j, k))
        cnf.add(-v_ij, *wits)

    # 9. Common-endpoint 7-gon exclusion
    if add_7gons:
        cap3_st = {(s, t): cnf.new_var() for (s, t) in G}
        for s, m, t in valid_triples:
            cnf.add(-G[(s, m)], -G[(m, t)], get_chi(s, m, t), cap3_st[(s, t)])

        cap4_st = {(s, t): cnf.new_var() for (s, t) in G}
        cap3_s = {}
        for s, u, v in valid_triples:
            v_su = col_is.get((s, u, 1))
            v_uv = col_is.get((u, v, 2))
            if v_su is None or v_uv is None:
                continue
            c3 = cnf.new_var()
            cap3_s[(s, u, v)] = c3
            cnf.add(-v_su, -v_uv, get_chi(s, u, v), c3)
        for (s, u, v), c3 in cap3_s.items():
            for t in out_G[v]:
                v_vt = col_is.get((v, t, 3))
                if v_vt is None or (s, t) not in G or (u, t) not in G:
                    continue
                cnf.add(-c3, -v_vt, get_chi(u, v, t), cap4_st[(s, t)])

        max_r_pair = {ij: max(z[1] for z in Delta[ij[0]][ij[1]]) for ij in G}

        cup4_s = {}
        for s, a, b in valid_triples:
            if max_r_pair[(a, b)] < 2:
                continue
            g_sa, g_ab, c_sab = G[(s, a)], G[(a, b)], get_chi(s, a, b)
            for c in out_G[b]:
                if (s, c) not in G or (a, c) not in G:
                    continue
                if max_r_pair[(b, c)] < 3:
                    continue
                key = (s, b, c)
                if key not in cup4_s:
                    cup4_s[key] = cnf.new_var()
                cnf.add(-g_sa, -g_ab, -G[(b, c)], -c_sab, -get_chi(a, b, c), cup4_s[key])

        cup5_s = {}
        cup5_st = {}
        for (s, b, c), c4 in cup4_s.items():
            for d in out_G[c]:
                if (s, d) not in G or (b, d) not in G:
                    continue
                if max_r_pair[(c, d)] < 4:
                    continue
                key = (s, c, d)
                if key not in cup5_s:
                    cup5_s[key] = cnf.new_var()
                cnf.add(-c4, -G[(c, d)], -get_chi(b, c, d), cup5_s[key])
                if (s, d) not in cup5_st:
                    cup5_st[(s, d)] = cnf.new_var()
                cnf.add(-cup5_s[key], cup5_st[(s, d)])

        for (s, t), c5 in cup5_st.items():
            cnf.add(-c5, -cap4_st[(s, t)])

        for (s, c, d), c5 in cup5_s.items():
            for t in out_G[d]:
                if (s, t) not in G or (c, t) not in G:
                    continue
                if max_r_pair[(d, t)] < 5:
                    continue
                cnf.add(-c5, -G[(d, t)], -get_chi(c, d, t), -cap3_st[(s, t)])

    # 10. 4-point signotope packets
    if add_packets:
        for p in range(S):
            for q in out_G[p]:
                g_pq = G[(p, q)]
                for r in out_G[q]:
                    if (p, r) not in G:
                        continue
                    g_qr = G[(q, r)]
                    e0 = get_chi(p, q, r)
                    for s in out_G[r]:
                        if (p, s) not in G or (q, s) not in G:
                            continue
                        g_rs = G[(r, s)]
                        e1 = get_chi(p, q, s)
                        e2 = get_chi(p, r, s)
                        e3 = get_chi(q, r, s)
                        for a, b, c in ((e0, e1, e2), (e1, e2, e3), (e0, e1, e3)):
                            cnf.add(-g_pq, -g_qr, -g_rs, -a, b, -c)
                            cnf.add(-g_pq, -g_qr, -g_rs, a, -b, c)

    # Exact 7-cup avoidance for force_e_mask == 63
    if force_e_mask == 63:
        e1, e2 = e_states[0], e_states[1]
        for u in in_G[e1]:
            if (u, e2) in G:
                cnf.add(-G[(u, e1)], -get_chi(u, e1, e2))

    # 11. Cardinality: sum A[i] >= target_N
    add_at_least_k(cnf, A, target_N)

    # Optional: M_7(5,6) <= 25 on the 35 states with h1 <= 4
    # (for exact |R|=27 with e_mask=63, |R_{<=4}| = 27 - 6 = 21 <= 24)
    if use_m756:
        no6 = [A[i] for i in range(S) if states[i][0] <= 4]
        cap_no6 = 24 if force_e_mask == 63 else 25
        add_at_least_k(cnf, [-v for v in no6], len(no6) - cap_no6)

    # Optional propositional binary-split unit literals
    for lit in append_units:
        cnf.add(lit)

    cnf.write(out_path)
    return cnf.nvars, len(cnf.clauses), time.time() - t0


if __name__ == "__main__":
    N = int(sys.argv[1])
    out = sys.argv[2]
    use_m756 = "--m756" in sys.argv
    no_pkts = "--no-packets" in sys.argv
    e_mask = None
    p1 = None
    units = []
    for a in sys.argv[3:]:
        if a.startswith("--e-mask="):
            e_mask = int(a.split("=", 1)[1])
        elif a.startswith("--p1="):
            p1 = int(a.split("=", 1)[1])
        elif a.startswith("--append-unit="):
            units.append(int(a.split("=", 1)[1]))
    nv, nc, dt = build_d7_ferrers(
        N,
        out,
        use_m756=use_m756,
        add_packets=(not no_pkts),
        force_e_mask=e_mask,
        force_p1=p1,
        append_units=units,
    )
    print(
        f"[D7-Ferrers N={N} m756={use_m756} e_mask={e_mask} p1={p1} units={units}] "
        f"vars={nv}, clauses={nc}, time={dt:.2f}s -> {out}"
    )
