#!/usr/bin/env python3
r"""
Exact Retained-Core SAT Encoder for C_7 <= 47 Regimes C-b and D-b
(K[-1] = w_* not in S_cup, K[-2] = m_* in S_cup).

Five exhaustive disjoint interleaving subcases for the terminal 5-cup
(m_*, r_1, r_2, r_3, r_4) starting at m_* = max(K \ {w_*}):
  --sub=disj : w_* not in {r1, r2, r3, r4} (4 extra terminal vertices R={r1,r2,r3,r4})
  --sub=eq1  : w_* == r_1 (3 extra vertices Q={r2,r3,r4}, K < Q)
  --sub=eq2  : w_* == r_2 (3 extra vertices Q={r1,r3,r4}, K\{w_*} < r1 < w_* < r3 < r4)
  --sub=eq3  : w_* == r_3 (3 extra vertices Q={r1,r2,r4}, K\{w_*} < r1 < r2 < w_* < r4)
  --sub=eq4  : w_* == r_4 (3 extra vertices Q={r1,r2,r3}, K\{w_*} < r1 < r2 < r3 < w_*)

Supports both Regime C-b (--u0=1 --v0=1 --min-srcs=5) and Regime D-b (--u0=2 --v0=2 --min-srcs=4).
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


def add_at_most_k(cnf, lits, k):
    n = len(lits)
    if k < 0:
        cnf.add()
        return
    if k >= n:
        return
    if k == 0:
        for l in lits:
            cnf.add(-l)
        return
    if k == 1 and n <= 12:
        for i in range(n):
            for j in range(i + 1, n):
                cnf.add(-lits[i], -lits[j])
        return
    s = [[cnf.new_var() for _ in range(k)] for _ in range(n - 1)]
    cnf.add(-lits[0], s[0][0])
    for j in range(1, k):
        cnf.add(-s[0][j])
    for i in range(1, n - 1):
        cnf.add(-lits[i], s[i][0])
        cnf.add(-s[i - 1][0], s[i][0])
        for j in range(1, k):
            cnf.add(-lits[i], -s[i - 1][j - 1], s[i][j])
            cnf.add(-s[i - 1][j], s[i][j])
        cnf.add(-lits[i], -s[i - 1][k - 1])
    cnf.add(-lits[n - 1], -s[n - 2][k - 1])


def add_at_least_k(cnf, lits, k):
    add_at_most_k(cnf, [-l for l in lits], len(lits) - k)


def add_exact_k(cnf, lits, k):
    add_at_most_k(cnf, lits, k)
    add_at_least_k(cnf, lits, k)


def build_c7_c2b(
    out_path,
    sub="disj",
    force_t=None,
    first_triple="cup",
    core_size=25,
    u0_exact=1,
    v0_max=1,
    min_srcs=5,
):
    t0 = time.time()
    _check(sub in ("disj", "eq1", "eq2", "eq3", "eq4"), f"invalid sub={sub}")
    _check(first_triple in ("cup", "cap"), f"invalid first_triple={first_triple}")

    states = []
    for h1 in range(4):
        for h2 in range(h1 + 1):
            for h3 in range(h2 + 1):
                for h4 in range(h3 + 1):
                    states.append((h1, h2, h3, h4))
    SK = len(states)
    _check(SK == 35, f"expected 35 states, got {SK}")
    s_idx = {h: i for i, h in enumerate(states)}
    idx_p2_cup = s_idx[(1, 1, 0, 0)]
    idx_p2_cap = s_idx[(2, 0, 0, 0)]
    p2 = idx_p2_cup if first_triple == "cup" else idx_p2_cap

    sc = [{(c + 1, r) for c, ht in enumerate(h) for r in range(1, ht + 1)} for h in states]
    W4 = [i for i, h in enumerate(states) if h[3] >= 1]
    Wlow = [i for i, h in enumerate(states) if h[3] == 0]

    max_corners = []
    for h in states:
        mc = []
        for c in range(1, 5):
            ht = h[c - 1]
            if ht == 0:
                continue
            if c == 4 or h[c] < ht:
                mc.append((c, ht))
        max_corners.append(mc)

    n_ext = 4 if sub == "disj" else 3
    V_TOT = SK + n_ext
    R_nodes = list(range(SK, V_TOT))

    n_free_r = {"eq1": 0, "eq2": 1, "eq3": 2, "eq4": 3, "disj": 4}[sub]

    forced_lt = [[False] * V_TOT for _ in range(V_TOT)]
    for i in range(SK):
        for j in range(SK):
            if i != j and sc[i].issubset(sc[j]):
                forced_lt[i][j] = True
    for j in range(2, SK):
        forced_lt[0][j] = True
        forced_lt[1][j] = True
        if j != p2:
            forced_lt[p2][j] = True
    for a in (0, 1, p2):
        for r in R_nodes:
            forced_lt[a][r] = True
    for a in range(n_ext):
        for b in range(a + 1, n_ext):
            forced_lt[R_nodes[a]][R_nodes[b]] = True
    for idx_r in range(n_free_r, n_ext):
        r = R_nodes[idx_r]
        for i in range(SK):
            forced_lt[i][r] = True

    for i in range(V_TOT):
        for j in range(V_TOT):
            if forced_lt[i][j]:
                _check(not forced_lt[j][i], f"antisymmetry failure ({i}, {j})")
                for k in range(V_TOT):
                    if forced_lt[j][k]:
                        _check(forced_lt[i][k], f"transitivity failure ({i}, {j}, {k})")

    Delta = [[[] for _ in range(SK)] for _ in range(SK)]
    for i in range(SK):
        for j in range(SK):
            if i == j or forced_lt[j][i]:
                continue
            d = set(sc[j] - sc[i])
            if i == 0:
                d = {z for z in d if z == (1, 1)}
            elif i == 1:
                d = {z for z in d if z in ((2, 1), (1, 2))}
            elif i == p2:
                if first_triple == "cup":
                    d = {z for z in d if z[0] <= 3 and z[1] <= 2}
                else:
                    d = {z for z in d if z[0] <= 2 and z[1] <= 3}
            Delta[i][j] = sorted(d)

    cnf = CNF()

    # 1. Activations A[0..V_TOT-1]
    A = [cnf.new_var() for _ in range(V_TOT)]
    cnf.add(A[0])
    cnf.add(A[1])
    cnf.add(A[p2])
    for r in R_nodes:
        cnf.add(A[r])
    add_exact_k(cnf, A[:SK], core_size)

    w4_lits = [A[i] for i in W4]
    if force_t is not None:
        add_exact_k(cnf, w4_lits, force_t)
    else:
        add_at_least_k(cnf, w4_lits, 8)
        add_at_most_k(cnf, w4_lits, 14)

    # 2. Cup-starter and cap-starter status
    ex_cup = [cnf.new_var() for _ in range(SK)]
    is_Scup = [cnf.new_var() for _ in range(SK)]
    for i in range(SK):
        cnf.add(-is_Scup[i], A[i])
        cnf.add(-ex_cup[i], A[i])
        cnf.add(-is_Scup[i], -ex_cup[i])
        cnf.add(-A[i], is_Scup[i], ex_cup[i])
    add_exact_k(cnf, ex_cup, u0_exact)
    add_at_most_k(cnf, [is_Scup[i] for i in W4], 13)

    if u0_exact == 1:
        is_wstar = ex_cup
    else:
        is_wstar = [cnf.new_var() for _ in range(SK)]
        add_exact_k(cnf, is_wstar, 1)
        for i in range(SK):
            cnf.add(-is_wstar[i], ex_cup[i])

    for a in (0, 1, p2):
        cnf.add(-is_wstar[a])
    if sub == "eq4":
        for i in Wlow:
            cnf.add(-is_wstar[i])

    is_Scap = {}
    ex_cap = {}
    for i in Wlow:
        v = cnf.new_var()
        ex = cnf.new_var()
        is_Scap[i] = v
        ex_cap[i] = ex
        cnf.add(-v, A[i])
        cnf.add(-ex, A[i])
        cnf.add(-v, -ex)
        cnf.add(-A[i], v, ex)
    add_at_most_k(cnf, [ex_cap[i] for i in Wlow], v0_max)

    # 3. Order variables O(i, j) on V_TOT
    O_var = {}
    for i in range(V_TOT):
        for j in range(i + 1, V_TOT):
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

    for i in range(V_TOT):
        for j in range(V_TOT):
            if i == j:
                continue
            s_ij, l_ij = o_status(i, j)
            if s_ij == "F":
                continue
            for k in range(V_TOT):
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

    # w_* = max K
    for w in range(SK):
        for j in range(SK):
            if j == w:
                continue
            st, lit = o_status(j, w)
            if st == "F":
                cnf.add(-is_wstar[w], -A[j])
            elif st == "V":
                cnf.add(-is_wstar[w], -A[j], lit)

    # m_* = max(K \ {w_*}) in S_cup
    is_mstar = [cnf.new_var() for _ in range(SK)]
    add_exact_k(cnf, is_mstar, 1)
    for i in range(SK):
        cnf.add(-is_mstar[i], is_Scup[i])
        cnf.add(-is_mstar[i], -is_wstar[i])
        for j in range(SK):
            if j == i:
                continue
            st, lit = o_status(j, i)
            if st == "F":
                cnf.add(-is_mstar[i], -A[j], is_wstar[j])
            elif st == "V":
                cnf.add(-is_mstar[i], -A[j], is_wstar[j], lit)

    for i in range(SK):
        for r in R_nodes:
            st, lit = o_status(i, r)
            if st == "V":
                cnf.add(-A[i], is_wstar[i], lit)
            elif st == "F":
                cnf.add(-A[i], is_wstar[i])
    if sub in ("eq2", "eq3", "eq4"):
        for w in range(SK):
            for idx_r in range(n_free_r):
                r = R_nodes[idx_r]
                st, lit = o_status(r, w)
                if st == "V":
                    cnf.add(-is_wstar[w], lit)
                elif st == "F":
                    cnf.add(-is_wstar[w])

    # 4. Active ordered pairs G[(i, j)]
    G = {}
    for i in range(V_TOT):
        for j in range(V_TOT):
            if i == j:
                continue
            st, lit = o_status(i, j)
            if st == "F":
                continue
            if i < SK and j < SK and not Delta[i][j]:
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

    # 5. Pair labels L[(i, j, z)] on K x K
    L = {}
    L_cup = {}
    L_cap = {}
    for (i, j), g in G.items():
        if i >= SK or j >= SK:
            continue
        dz = Delta[i][j]
        lvs = []
        for z in dz:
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

    # 6. Triples & chi
    chi = {}

    def get_chi(i, j, k):
        key = tuple(sorted((i, j, k)))
        if key not in chi:
            chi[key] = cnf.new_var()
        return chi[key]

    out_G = [[] for _ in range(V_TOT)]
    in_G = [[] for _ in range(V_TOT)]
    for i, j in G:
        out_G[i].append(j)
        in_G[j].append(i)

    valid_triples = []
    for p in range(V_TOT):
        for q in out_G[p]:
            for r in out_G[q]:
                if (p, r) in G:
                    valid_triples.append((p, q, r))
                    get_chi(p, q, r)

    # Exact prefix attainment at p1=1 and p2
    for j in out_G[1]:
        if j >= SK:
            continue
        c01j = get_chi(0, 1, j)
        v21 = L.get((1, j, (2, 1)))
        v12 = L.get((1, j, (1, 2)))
        if v21 is not None:
            cnf.add(-v21, c01j)
            cnf.add(-G[(1, j)], -c01j, v21)
        else:
            cnf.add(-G[(1, j)], -c01j)
        if v12 is not None:
            cnf.add(-v12, -c01j)
            cnf.add(-G[(1, j)], c01j, v12)
        else:
            cnf.add(-G[(1, j)], c01j)

    for j in out_G[p2]:
        if j >= SK:
            continue
        c0 = get_chi(0, p2, j)
        c1 = get_chi(1, p2, j)
        g = G[(p2, j)]

        def bind(z, fwd, bwd):
            vz = L.get((p2, j, z))
            if vz is not None:
                for cl in fwd:
                    cnf.add(-vz, *cl)
                cnf.add(-g, *bwd, vz)
            else:
                cnf.add(-g, *bwd)

        if first_triple == "cup":
            bind((3, 1), [(c1,), (c0,)], [-c1, -c0])
            bind((3, 2), [(c1,), (-c0,)], [-c1, c0])
            bind((2, 2), [(-c1,), (c0,)], [c1, -c0])
            bind((1, 2), [(-c1,), (-c0,)], [c1, c0])
        else:
            bind((1, 3), [(-c1,), (-c0,)], [c1, c0])
            bind((2, 3), [(-c1,), (c0,)], [c1, -c0])
            bind((2, 2), [(c1,), (-c0,)], [-c1, c0])
            bind((2, 1), [(c1,), (c0,)], [-c1, -c0])

    # 7. Rank growth on K triples
    for p, q, r in valid_triples:
        if p >= SK or q >= SK or r >= SK:
            continue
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

    # 8. Terminal 5-cup clauses from m_* = max(K \ {w_*})
    if sub == "disj":
        r1, r2, r3, r4 = R_nodes
        cnf.add(get_chi(r1, r2, r3))
        cnf.add(get_chi(r2, r3, r4))
        for i in range(SK):
            cnf.add(-is_mstar[i], get_chi(i, r1, r2))
    else:
        q1, q2, q3 = R_nodes
        for i in range(SK):
            for w in range(SK):
                if i == w or (i, w) not in G:
                    continue
                if sub == "eq1":
                    cnf.add(-is_mstar[i], -is_wstar[w], get_chi(i, w, q1))
                    cnf.add(-is_mstar[i], -is_wstar[w], get_chi(w, q1, q2))
                elif sub == "eq2":
                    cnf.add(-is_mstar[i], -is_wstar[w], get_chi(i, q1, w))
                    cnf.add(-is_mstar[i], -is_wstar[w], get_chi(q1, w, q2))
                    cnf.add(-is_mstar[i], -is_wstar[w], get_chi(w, q2, q3))
                elif sub == "eq3":
                    cnf.add(-is_mstar[i], -is_wstar[w], get_chi(i, q1, q2))
                    cnf.add(-is_mstar[i], -is_wstar[w], get_chi(q1, q2, w))
                    cnf.add(-is_mstar[i], -is_wstar[w], get_chi(q2, w, q3))
                elif sub == "eq4":
                    cnf.add(-is_mstar[i], -is_wstar[w], get_chi(i, q1, q2))
                    cnf.add(-is_mstar[i], -is_wstar[w], get_chi(q2, q3, w))
        if sub == "eq1":
            cnf.add(get_chi(q1, q2, q3))
        if sub == "eq4":
            cnf.add(get_chi(q1, q2, q3))

    # 9. Ambient outgoing thresholds U_cup, U_cap
    U_cup = {k: {ij: cnf.new_var() for ij in G} for k in (3, 4, 5)}
    U_cap = {k: {ij: cnf.new_var() for ij in G} for k in (3, 4, 5)}
    U_cup[2] = G
    U_cap[2] = G
    for ij in G:
        for k in (3, 4, 5):
            cnf.add(-U_cup[k][ij], U_cup[k - 1][ij])
            cnf.add(-U_cap[k][ij], U_cap[k - 1][ij])

    for (i, j), g in G.items():
        if j < SK:
            cnf.add(-g, -is_Scup[j], U_cap[3][(i, j)])
            if j in is_Scap:
                cnf.add(-g, -is_Scap[j], U_cup[3][(i, j)])

    for p, q, r in valid_triples:
        g_pq = G[(p, q)]
        c_var = get_chi(p, q, r)
        for k in (2, 3, 4):
            cnf.add(-g_pq, -c_var, -U_cup[k][(q, r)], U_cup[k + 1][(p, q)])
            cnf.add(-g_pq, c_var, -U_cap[k][(q, r)], U_cap[k + 1][(p, q)])
        cnf.add(-g_pq, -c_var, -U_cup[5][(q, r)])
        cnf.add(-g_pq, c_var, -U_cap[5][(q, r)])
        if p < SK and q < SK:
            for x in range(1, 5):
                vx = cup_is.get((p, q, x))
                if vx is not None and 6 - x <= 5:
                    cnf.add(-vx, -c_var, -U_cup[6 - x][(q, r)])
            for y in range(1, 4):
                vy = cap_is.get((p, q, y))
                if vy is not None and 6 - y <= 5:
                    cnf.add(-vy, c_var, -U_cap[6 - y][(q, r)])

    # Two-color vertex budget
    for v in range(1, SK):
        for x, y in max_corners[v]:
            kc, kp = 6 - x, 6 - y
            if kc <= 5 and kp <= 5:
                for w in out_G[v]:
                    cnf.add(-A[v], -U_cup[kc][(v, w)], -U_cap[kp][(v, w)])

    # 10. Exact internal core outgoing 5-cup paths in S_cup subset K -> >= min_srcs
    G_scup = {}
    for (i, j), g in G.items():
        if i >= SK or j >= SK:
            continue
        v = cnf.new_var()
        G_scup[(i, j)] = v
        cnf.add(-v, g)
        cnf.add(-v, is_Scup[i])
        cnf.add(-v, is_Scup[j])
        cnf.add(-g, -is_Scup[i], -is_Scup[j], v)

    T = {2: G_scup}
    for k in (3, 4, 5):
        T[k] = {ij: cnf.new_var() for ij in G_scup}
        for (i, j), tk_ij in T[k].items():
            wits = []
            for t in out_G[j]:
                if t >= SK or (i, t) not in G_scup:
                    continue
                w = cnf.new_var()
                wits.append(w)
                c_ijt = get_chi(i, j, t)
                t_prev = T[k - 1][(j, t)]
                g_ij = G_scup[(i, j)]
                cnf.add(-w, g_ij)
                cnf.add(-w, c_ijt)
                cnf.add(-w, t_prev)
                cnf.add(-g_ij, -c_ijt, -t_prev, w)
                cnf.add(-w, tk_ij)
            cnf.add(-tk_ij, *wits)

    src_vars = []
    for i in range(SK):
        outs = [T[5][(i, j)] for j in out_G[i] if (i, j) in T[5]]
        sv = cnf.new_var()
        src_vars.append(sv)
        cnf.add(-sv, *outs)
        for o in outs:
            cnf.add(-o, sv)
    add_at_least_k(cnf, src_vars, min_srcs)

    # 11. Common-endpoint 7-gon exclusion on K U R
    cup3_s = {}
    cap3_s = {}
    for s, a, b in valid_triples:
        c = get_chi(s, a, b)
        vu = cnf.new_var()
        cup3_s[(s, a, b)] = vu
        cnf.add(-G[(s, a)], -G[(a, b)], -c, vu)
        vp = cnf.new_var()
        cap3_s[(s, a, b)] = vp
        cnf.add(-G[(s, a)], -G[(a, b)], c, vp)

    cup4_s, cup4_st = {}, {}
    cap4_s, cap4_st = {}, {}
    for (s, a, b), vu in cup3_s.items():
        vp = cap3_s[(s, a, b)]
        for c_pt in out_G[b]:
            if (s, c_pt) not in G or (a, c_pt) not in G:
                continue
            chi_abc = get_chi(a, b, c_pt)
            g_bc = G[(b, c_pt)]
            key = (s, b, c_pt)
            if key not in cup4_s:
                cup4_s[key] = cnf.new_var()
                cap4_s[key] = cnf.new_var()
            if (s, c_pt) not in cup4_st:
                cup4_st[(s, c_pt)] = cnf.new_var()
                cap4_st[(s, c_pt)] = cnf.new_var()
            cnf.add(-vu, -g_bc, -chi_abc, cup4_s[key])
            cnf.add(-cup4_s[key], cup4_st[(s, c_pt)])
            cnf.add(-vp, -g_bc, chi_abc, cap4_s[key])
            cnf.add(-cap4_s[key], cap4_st[(s, c_pt)])

    cup5_st, cap5_st = {}, {}
    for (s, b, c_pt), c4u in cup4_s.items():
        c4p = cap4_s[(s, b, c_pt)]
        for t in out_G[c_pt]:
            if (s, t) not in G or (b, t) not in G:
                continue
            chi_bct = get_chi(b, c_pt, t)
            g_ct = G[(c_pt, t)]
            if (s, t) not in cup5_st:
                cup5_st[(s, t)] = cnf.new_var()
                cap5_st[(s, t)] = cnf.new_var()
            cnf.add(-c4u, -g_ct, -chi_bct, cup5_st[(s, t)])
            cnf.add(-c4p, -g_ct, chi_bct, cap5_st[(s, t)])

    for st_pair in cup5_st:
        if st_pair in cap4_st:
            cnf.add(-cup5_st[st_pair], -cap4_st[st_pair])
        if st_pair in cup4_st:
            cnf.add(-cap5_st[st_pair], -cup4_st[st_pair])

    # 12. 4-point signotope packets on all ordered quadruples in K U R
    for p in range(V_TOT):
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

    cnf.write(out_path)
    return cnf.nvars, len(cnf.clauses), time.time() - t0


if __name__ == "__main__":
    out = sys.argv[1]
    sub = "disj"
    force_t = None
    ft = "cup"
    core_size = 25
    u0_exact = 1
    v0_max = 1
    min_srcs = 5
    for a in sys.argv[2:]:
        if a.startswith("--sub="):
            sub = a.split("=", 1)[1]
        elif a.startswith("--t="):
            force_t = int(a.split("=", 1)[1])
        elif a.startswith("--first="):
            ft = a.split("=", 1)[1]
        elif a.startswith("--core="):
            core_size = int(a.split("=", 1)[1])
        elif a.startswith("--u0="):
            u0_exact = int(a.split("=", 1)[1])
        elif a.startswith("--v0="):
            v0_max = int(a.split("=", 1)[1])
        elif a.startswith("--min-srcs="):
            min_srcs = int(a.split("=", 1)[1])
    nv, nc, dt = build_c7_c2b(
        out,
        sub=sub,
        force_t=force_t,
        first_triple=ft,
        core_size=core_size,
        u0_exact=u0_exact,
        v0_max=v0_max,
        min_srcs=min_srcs,
    )
    print(
        f"[C7-C2b sub={sub} t={force_t} first={ft} core={core_size} u0={u0_exact} v0={v0_max}] "
        f"vars={nv}, clauses={nc}, time={dt:.2f}s -> {out}"
    )
