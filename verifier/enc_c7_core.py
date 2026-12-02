#!/usr/bin/env python3
r"""
Exact Retained-Core SAT Encoder for C_7 <= 47 Regimes A, B, C-a, and D-a.

For a planar point set S in general position with distinct x-coordinates avoiding
a 6-cap, 6-cup, and convex 7-gon, let K = S \ E_cap (points not ending an ambient 5-cap).
Every v in K has its ambient incoming Ferrers state F_S(v) in the 35-state universe [4] x [3]:
  - W4   = {i : h4 >= 1} (15 width-4 states: v in K cap E_cup)
  - Wlow = {i : h4 == 0} (20 width-<=3 states: v in K \ E_cup)

Modes supported:
  --mode=c7_50     : u0 = 0, v0 = 0 (Regime A t=7 with core=25, min_srcs=6; Regime B with core=24, min_srcs=5)
  --mode=c7_49_c1  : u0 = 0, v0 <= 1 (Regime A t=8..13 with core=25, min_srcs=6; relaxation of v0=0)
  --mode=c7_49_c2a : u0 >= 1, max(K) in S_cup, v0 <= v0_max (Regime C-a: u0=1, v0<=1, min_srcs=5;
                     Regime D-a: u0=2, v0<=2, min_srcs=4)
  --mode=c7_49_c2b : u0 >= 1, max(K) not in S_cup (no terminal 5-cup witness R)

Optional flags:
  --t=T              : fix exact width-4 count t = |K cap E_cup|
  --first=cup|cap    : fix orientation of ambient first triple (p0, p1, p2)
  --core=K           : core cardinality |K| (25 or 24)
  --u0=U             : exact cup-starter exception count in K \ S_cup
  --v0=V             : upper bound on cap-starter exception count in (K \ E_cup) \ S_cap
  --min-srcs=M       : lower bound on internal 5-cup sources in S_cup subset K
  --append-unit=L    : append exact propositional split unit clause L (e.g. +5 or -5 for A[4])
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


def build_c7_core(
    out_path,
    mode="c7_49_c2a",
    force_t=None,
    first_triple=None,
    core_size=25,
    u0_exact=0,
    v0_max=1,
    min_srcs=None,
    append_units=(),
):
    t0 = time.time()
    if min_srcs is None:
        min_srcs = 6 if mode in ("c7_50", "c7_49_c1") else 5

    states = []
    for h1 in range(4):
        for h2 in range(h1 + 1):
            for h3 in range(h2 + 1):
                for h4 in range(h3 + 1):
                    states.append((h1, h2, h3, h4))
    SK = len(states)
    _check(SK == 35, f"expected 35 states, got {SK}")
    s_idx = {h: i for i, h in enumerate(states)}
    _check(states[0] == (0, 0, 0, 0) and states[1] == (1, 0, 0, 0), "bad initial states")
    idx_p2_cup = s_idx[(1, 1, 0, 0)]
    idx_p2_cap = s_idx[(2, 0, 0, 0)]

    sc = [{(c + 1, r) for c, ht in enumerate(h) for r in range(1, ht + 1)} for h in states]
    W4 = [i for i, h in enumerate(states) if h[3] >= 1]
    Wlow = [i for i, h in enumerate(states) if h[3] == 0]
    _check(len(W4) == 15 and len(Wlow) == 20, "bad W4/Wlow partition")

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

    use_R = mode in ("c7_50", "c7_49_c1", "c7_49_c2a")
    V_TOT = SK + (4 if use_R else 0)
    R_nodes = list(range(SK, V_TOT))

    forced_lt = [[False] * V_TOT for _ in range(V_TOT)]
    for i in range(SK):
        for j in range(SK):
            if i != j and sc[i].issubset(sc[j]):
                forced_lt[i][j] = True
    for j in range(2, SK):
        forced_lt[0][j] = True
        forced_lt[1][j] = True
    if first_triple == "cup":
        p2 = idx_p2_cup
        for j in range(2, SK):
            if j != p2:
                forced_lt[p2][j] = True
    elif first_triple == "cap":
        p2 = idx_p2_cap
        for j in range(2, SK):
            if j != p2:
                forced_lt[p2][j] = True
    elif first_triple is None:
        p2 = None
    else:
        raise ValueError(f"invalid first_triple: {first_triple}")

    if use_R:
        for i in range(SK):
            for r in R_nodes:
                forced_lt[i][r] = True
        for a in range(len(R_nodes)):
            for b in range(a + 1, len(R_nodes)):
                forced_lt[R_nodes[a]][R_nodes[b]] = True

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
            elif p2 is not None and i == p2:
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
    if p2 is not None:
        cnf.add(A[p2])
    else:
        cnf.add(A[idx_p2_cup], A[idx_p2_cap])
    for r in R_nodes:
        cnf.add(A[r])

    add_exact_k(cnf, A[:SK], core_size)

    w4_lits = [A[i] for i in W4]
    if force_t is not None:
        add_exact_k(cnf, w4_lits, force_t)
    else:
        if mode == "c7_50":
            add_at_least_k(cnf, w4_lits, 9)
            add_at_most_k(cnf, w4_lits, 13)
        elif mode == "c7_49_c1":
            add_at_least_k(cnf, w4_lits, 8)
            add_at_most_k(cnf, w4_lits, 13)
        elif mode in ("c7_49_c2a", "c7_49_c2b"):
            add_at_least_k(cnf, w4_lits, 8)
            add_at_most_k(cnf, w4_lits, 14)

    # 2. Cup-starter and cap-starter status variables
    is_Scup = [None] * SK
    if mode in ("c7_50", "c7_49_c1"):
        for i in range(SK):
            is_Scup[i] = A[i]
    else:
        ex_cup = [cnf.new_var() for _ in range(SK)]
        for i in range(SK):
            v = cnf.new_var()
            is_Scup[i] = v
            cnf.add(-v, A[i])
            cnf.add(-ex_cup[i], A[i])
            cnf.add(-v, -ex_cup[i])
            cnf.add(-A[i], v, ex_cup[i])
        add_exact_k(cnf, ex_cup, u0_exact)
        add_at_most_k(cnf, [is_Scup[i] for i in W4], 13)

    is_Scap = {}
    if mode == "c7_50":
        for i in Wlow:
            is_Scap[i] = A[i]
    else:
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

    for i in range(SK):
        for j in range(SK):
            if i == j:
                continue
            s_ij, l_ij = o_status(i, j)
            if s_ij == "F":
                continue
            for k in range(SK):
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

    # 4. Active ordered pairs G[(i, j)] on K U R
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

    # 6. Triple orientations chi[{i,j,k}]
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

    if p2 is not None:
        for j in out_G[p2]:
            if j >= SK:
                continue
            c0 = get_chi(0, p2, j)
            c1 = get_chi(1, p2, j)
            g = G[(p2, j)]

            def bind(z, cond_clauses_fwd, cond_bwd):
                vz = L.get((p2, j, z))
                if vz is not None:
                    for cl in cond_clauses_fwd:
                        cnf.add(-vz, *cl)
                    cnf.add(-g, *cond_bwd, vz)
                else:
                    cnf.add(-g, *cond_bwd)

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
        if r >= SK:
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

    # 8. Terminal max-vertex witness (if use_R) or max-K pinning (c7_49_c2b)
    if use_R:
        r1, r2, r3, r4 = R_nodes
        cnf.add(get_chi(r1, r2, r3))
        cnf.add(get_chi(r2, r3, r4))
        is_max = [cnf.new_var() for _ in range(SK)]
        add_exact_k(cnf, is_max, 1)
        for i in range(SK):
            cnf.add(-is_max[i], A[i])
            if mode == "c7_49_c2a":
                cnf.add(-is_max[i], is_Scup[i])
            for j in range(SK):
                if i == j:
                    continue
                st, lit = o_status(j, i)
                if st == "F":
                    cnf.add(-is_max[i], -A[j])
                elif st == "V":
                    cnf.add(-is_max[i], -A[j], lit)
            cnf.add(-is_max[i], get_chi(i, r1, r2))
            cnf.add(-is_max[i], get_chi(i, r1, r3))
    elif mode == "c7_49_c2b":
        for i in range(SK):
            for j in range(SK):
                if i == j:
                    continue
                st, lit = o_status(j, i)
                if st == "F":
                    cnf.add(-ex_cup[i], -A[j])
                elif st == "V":
                    cnf.add(-ex_cup[i], -A[j], lit)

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
        cnf.add(-g_pq, -c_var, -U_cup[5][(q, r)])
        for k in (2, 3, 4):
            cnf.add(-g_pq, c_var, -U_cap[k][(q, r)], U_cap[k + 1][(p, q)])
        cnf.add(-g_pq, c_var, -U_cap[5][(q, r)])
        if p < SK and q < SK:
            for x in range(1, 5):
                vx = cup_is.get((p, q, x))
                if vx is None:
                    continue
                k_forbid = 6 - x
                if k_forbid <= 5:
                    cnf.add(-vx, -c_var, -U_cup[k_forbid][(q, r)])
            for y in range(1, 4):
                vy = cap_is.get((p, q, y))
                if vy is None:
                    continue
                k_forbid = 6 - y
                if k_forbid <= 5:
                    cnf.add(-vy, c_var, -U_cap[k_forbid][(q, r)])

    # Two-color vertex budget
    for v in range(1, SK):
        for x, y in max_corners[v]:
            kc = 6 - x
            kp = 6 - y
            if kc <= 5 and kp <= 5:
                for w in out_G[v]:
                    cnf.add(-A[v], -U_cup[kc][(v, w)], -U_cap[kp][(v, w)])

    # 10. Exact internal core outgoing 5-cup paths in S_cup subset K -> >= min_srcs
    G_scup = {}
    for (i, j), g in G.items():
        if i >= SK or j >= SK:
            continue
        if mode in ("c7_50", "c7_49_c1"):
            G_scup[(i, j)] = g
        else:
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
        v_u = cnf.new_var()
        cup3_s[(s, a, b)] = v_u
        cnf.add(-G[(s, a)], -G[(a, b)], -c, v_u)
        v_p = cnf.new_var()
        cap3_s[(s, a, b)] = v_p
        cnf.add(-G[(s, a)], -G[(a, b)], c, v_p)

    cup4_s, cup4_st = {}, {}
    cap4_s, cap4_st = {}, {}
    for (s, a, b), v_u in cup3_s.items():
        v_p = cap3_s[(s, a, b)]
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
            cnf.add(-v_u, -g_bc, -chi_abc, cup4_s[key])
            cnf.add(-cup4_s[key], cup4_st[(s, c_pt)])
            cnf.add(-v_p, -g_bc, chi_abc, cap4_s[key])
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

    for lit in append_units:
        cnf.add(lit)

    cnf.write(out_path)
    return cnf.nvars, len(cnf.clauses), time.time() - t0


if __name__ == "__main__":
    out = sys.argv[1]
    mode = "c7_50"
    force_t = None
    first = None
    core_size = 25
    u0_exact = 0
    v0_max = 1
    min_srcs = None
    units = []
    for a in sys.argv[2:]:
        if a.startswith("--mode="):
            mode = a.split("=", 1)[1]
        elif a.startswith("--t="):
            force_t = int(a.split("=", 1)[1])
        elif a.startswith("--first="):
            first = a.split("=", 1)[1]
        elif a.startswith("--core="):
            core_size = int(a.split("=", 1)[1])
        elif a.startswith("--u0="):
            u0_exact = int(a.split("=", 1)[1])
        elif a.startswith("--v0="):
            v0_max = int(a.split("=", 1)[1])
        elif a.startswith("--min-srcs="):
            min_srcs = int(a.split("=", 1)[1])
        elif a.startswith("--append-unit="):
            units.append(int(a.split("=", 1)[1]))
    nv, nc, dt = build_c7_core(
        out,
        mode=mode,
        force_t=force_t,
        first_triple=first,
        core_size=core_size,
        u0_exact=u0_exact,
        v0_max=v0_max,
        min_srcs=min_srcs,
        append_units=units,
    )
    print(
        f"[C7-Core mode={mode} t={force_t} first={first} core={core_size} u0={u0_exact} v0={v0_max}] "
        f"vars={nv}, clauses={nc}, time={dt:.2f}s -> {out}"
    )
