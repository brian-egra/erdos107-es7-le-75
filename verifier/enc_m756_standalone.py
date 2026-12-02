#!/usr/bin/env python3
r"""
Standalone SAT Encoder for M_7(5, 6) <= 25 (pure-RUP LRAT certificate generator).

Proves: Every planar point set S in general position with distinct x-coordinates avoiding:
  (1) a 5-cap,
  (2) a 6-cup,
  (3) a convex 7-gon
has |S| <= 25.

Exact 35-state incoming Ferrers down-set universe [4] x [3]:
  For u < v in S:
    d(u, v) = (r(u, v), b(u, v)) in [4] x [3], where
      r(u, v) + 1 = max cup length ending at (u, v)  in {2, 3, 4, 5} => r in {1, 2, 3, 4}
      b(u, v) + 1 = max cap length ending at (u, v)  in {2, 3, 4}    => b in {1, 2, 3}
    F(v) = down-set of { d(u, v) : u < v } in [4] x [3] (35 states: 3 >= h1 >= h2 >= h3 >= h4 >= 0).

Sound necessary schemas:
  1. Injectivity and strict-inclusion chronology on the 35 states.
  2. First two points are always state 0=(0,0,0,0) and state 1=(1,0,0,0), with 0 < 1 < j (j >= 2).
     Optional exact 2-way split `--first=cup|cap` fixes 3rd point p2=(1,1,0,0) or (2,0,0,0)
     with 0 < 1 < p2 < all other j.
  3. Exact pair labels L[(i,j,z)] for z in F(j) \ F(i) (with row/col restrictions for i=0, i=1, i=p2).
  4. Exact corner attainment on every maximal corner of every active state j.
  5. Exact backward cup attainment (r >= 2) and exact backward cap attainment (b >= 2).
  6. Monotone rank growth on every valid chronological triple (p, q, r).
  7. Common-endpoint 7-gon exclusion: no (5-cup + 4-cap) sharing endpoints (s, t).
  8. 4-point signotope packet axioms on all valid chronological quadruples.
  9. Cardinality: sum A[i] >= target_N (26 for UNSAT proof, 25 for SAT calibration).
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


def build_m756(target_N, out_path, first_triple=None):
    t0 = time.time()
    states = [
        (h1, h2, h3, h4)
        for h1 in range(4)
        for h2 in range(h1 + 1)
        for h3 in range(h2 + 1)
        for h4 in range(h3 + 1)
    ]
    S = len(states)
    _check(S == 35, f"expected 35 states, got {S}")
    s_idx = {h: i for i, h in enumerate(states)}
    idx_cup = s_idx[(1, 1, 0, 0)]
    idx_cap = s_idx[(2, 0, 0, 0)]
    sc = [{(c + 1, r) for c, ht in enumerate(h) for r in range(1, ht + 1)} for h in states]
    max_corners = [
        [(c, h[c - 1]) for c in range(1, 5) if h[c - 1] > 0 and (c == 4 or h[c] < h[c - 1])]
        for h in states
    ]

    forced_lt = [[(i != j and sc[i].issubset(sc[j])) for j in range(S)] for i in range(S)]
    for j in range(2, S):
        forced_lt[0][j] = True
        forced_lt[1][j] = True
    p2 = None
    if first_triple == "cup":
        p2 = idx_cup
        for j in range(2, S):
            if j != p2:
                forced_lt[p2][j] = True
    elif first_triple == "cap":
        p2 = idx_cap
        for j in range(2, S):
            if j != p2:
                forced_lt[p2][j] = True
    elif first_triple is not None:
        raise ValueError(f"invalid first_triple: {first_triple}")

    for i in range(S):
        for j in range(S):
            if forced_lt[i][j]:
                _check(not forced_lt[j][i], f"antisymmetry failure ({i}, {j})")
                for k in range(S):
                    if forced_lt[j][k]:
                        _check(forced_lt[i][k], f"transitivity failure ({i}, {j}, {k})")

    Delta = [[[] for _ in range(S)] for _ in range(S)]
    for i in range(S):
        for j in range(S):
            if i == j or forced_lt[j][i]:
                continue
            d = set(sc[j] - sc[i])
            if i == 0:
                d = {z for z in d if z == (1, 1)}
            elif i == 1:
                d = {z for z in d if z in ((2, 1), (1, 2))}
            elif p2 is not None and i == p2:
                if first_triple == "cup":
                    d = {z for z in d if z[0] <= 3 and z[1] <= 2}
                else:
                    d = {z for z in d if z[0] <= 2 and z[1] <= 3}
            Delta[i][j] = sorted(d)

    cnf = CNF()
    A = [cnf.new_var() for _ in range(S)]
    cnf.add(A[0])
    cnf.add(A[1])
    if p2 is not None:
        cnf.add(A[p2])
    else:
        cnf.add(A[idx_cup], A[idx_cap])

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
        return ("V", O_var[(i, j)]) if i < j else ("V", -O_var[(j, i)])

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

    L = {}
    L_cup = {}
    L_cap = {}
    for (i, j), g in G.items():
        lvs = []
        for z in Delta[i][j]:
            v = cnf.new_var()
            L[(i, j, z)] = v
            lvs.append(v)
            cnf.add(-v, g)
            L_cup.setdefault((i, j, z[0]), []).append(v)
            L_cap.setdefault((i, j, z[1]), []).append(v)
        cnf.add(-g, *lvs)
        for a in range(len(lvs)):
            for b in range(a + 1, len(lvs)):
                cnf.add(-lvs[a], -lvs[b])

    cup_is = {}
    cap_is = {}
    for (i, j, x), lvs in L_cup.items():
        if len(lvs) == 1:
            cup_is[(i, j, x)] = lvs[0]
        else:
            v = cnf.new_var()
            cup_is[(i, j, x)] = v
            cnf.add(-v, *lvs)
            for lv in lvs:
                cnf.add(-lv, v)
    for (i, j, y), lvs in L_cap.items():
        if len(lvs) == 1:
            cap_is[(i, j, y)] = lvs[0]
        else:
            v = cnf.new_var()
            cap_is[(i, j, y)] = v
            cnf.add(-v, *lvs)
            for lv in lvs:
                cnf.add(-lv, v)

    # Corner attainment
    for j in range(1, S):
        for z in max_corners[j]:
            cands = [L[(i, j, z)] for i in range(S) if (i, j, z) in L]
            cnf.add(-A[j], *cands)

    chi = {}

    def get_chi(i, j, k):
        key = tuple(sorted((i, j, k)))
        if key not in chi:
            chi[key] = cnf.new_var()
        return chi[key]

    out_G = [[] for _ in range(S)]
    in_G = [[] for _ in range(S)]
    for i, j in G:
        out_G[i].append(j)
        in_G[j].append(i)

    valid_triples = []
    for p in range(S):
        for q in out_G[p]:
            for r in out_G[q]:
                if (p, r) in G:
                    valid_triples.append((p, q, r))
                    c_var = get_chi(p, q, r)
                    for x1 in range(1, 5):
                        v1 = cup_is.get((p, q, x1))
                        if v1 is None:
                            continue
                        for x2 in range(1, x1 + 1):
                            v2 = cup_is.get((q, r, x2))
                            if v2 is not None:
                                cnf.add(-v1, -v2, -c_var)
                    for y1 in range(1, 4):
                        v1 = cap_is.get((p, q, y1))
                        if v1 is None:
                            continue
                        for y2 in range(1, y1 + 1):
                            v2 = cap_is.get((q, r, y2))
                            if v2 is not None:
                                cnf.add(-v1, -v2, c_var)

    # Exact backward cup attainment (r >= 2) and backward cap attainment (b >= 2)
    for (i, j, x), v_ij in cup_is.items():
        if x < 2:
            continue
        wits = []
        for t in in_G[i]:
            if (t, j) not in G:
                continue
            v_ti = cup_is.get((t, i, x - 1))
            if v_ti is None:
                continue
            w = cnf.new_var()
            wits.append(w)
            cnf.add(-w, v_ti)
            cnf.add(-w, get_chi(t, i, j))
        cnf.add(-v_ij, *wits)

    for (i, j, y), v_ij in cap_is.items():
        if y < 2:
            continue
        wits = []
        for t in in_G[i]:
            if (t, j) not in G:
                continue
            v_ti = cap_is.get((t, i, y - 1))
            if v_ti is None:
                continue
            w = cnf.new_var()
            wits.append(w)
            cnf.add(-w, v_ti)
            cnf.add(-w, -get_chi(t, i, j))
        cnf.add(-v_ij, *wits)

    # Common-endpoint 7-gon exclusion: no (5-cup + 4-cap) sharing endpoints (s, t)
    cap3_s = {}
    cap4_st = {}
    for s, a, b in valid_triples:
        v_ab = cap_is.get((a, b, 2))
        if v_ab is None:
            continue
        c3 = cnf.new_var()
        cap3_s[(s, a, b)] = c3
        cnf.add(-G[(s, a)], -v_ab, get_chi(s, a, b), c3)
    for (s, a, b), c3 in cap3_s.items():
        for t in out_G[b]:
            v_bt = cap_is.get((b, t, 3))
            if v_bt is None or (s, t) not in G or (a, t) not in G:
                continue
            if (s, t) not in cap4_st:
                cap4_st[(s, t)] = cnf.new_var()
            cnf.add(-c3, -v_bt, get_chi(a, b, t), cap4_st[(s, t)])

    max_x = {ij: max(z[0] for z in Delta[ij[0]][ij[1]]) for ij in G}
    cup4_s = {}
    for s, a, b in valid_triples:
        if max_x[(a, b)] < 2:
            continue
        g_sa, g_ab, c_sab = G[(s, a)], G[(a, b)], get_chi(s, a, b)
        for c in out_G[b]:
            if (s, c) not in G or (a, c) not in G or max_x[(b, c)] < 3:
                continue
            key = (s, b, c)
            if key not in cup4_s:
                cup4_s[key] = cnf.new_var()
            cnf.add(-g_sa, -g_ab, -G[(b, c)], -c_sab, -get_chi(a, b, c), cup4_s[key])

    for (s, b, c), c4 in cup4_s.items():
        for t in out_G[c]:
            if (s, t) not in cap4_st or (b, t) not in G:
                continue
            v_ct = cup_is.get((c, t, 4))
            if v_ct is None:
                continue
            cnf.add(-c4, -v_ct, -get_chi(b, c, t), -cap4_st[(s, t)])

    # 4-point signotope packets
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

    add_at_least_k(cnf, A, target_N)
    cnf.write(out_path)
    return cnf.nvars, len(cnf.clauses), time.time() - t0


if __name__ == "__main__":
    N = int(sys.argv[1])
    out = sys.argv[2]
    ft = None
    for a in sys.argv[3:]:
        if a.startswith("--first="):
            ft = a.split("=", 1)[1]
    nv, nc, dt = build_m756(N, out, first_triple=ft)
    print(f"[M756 N={N} first={ft}] vars={nv}, clauses={nc}, time={dt:.2f}s -> {out}")
