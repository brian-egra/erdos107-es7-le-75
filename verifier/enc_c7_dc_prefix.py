#!/usr/bin/env python3
r"""
Exact 180-Degree-Rotation Complete-Prefix SAT Encoder for C_7 <= 47 Regime D-c.

In Regime D (|S| = 48, u_0 = 2, v_0 <= 2, |S_cup| = |E_cap| = 23, W = {w_1 < w_2}):
after eliminating Regimes D-a and D-b on both S and its 180-degree rotation -S,
necessarily S_cup < w_1 < w_2 < E_cap, so K = S_cup U {w_1, w_2} is the exact
25-point leftmost prefix of S. Consequently:
  1. Every active state j in K satisfies exact internal corner attainment and
     exact internal backward cup/cap attainment inside K.
  2. Every node of the ambient 5-cup (m_*, r_1, r_2, r_3, r_4) starting at
     m_* = max(S_cup) outside {w_1, w_2} lies in E_cap > w_2, leaving exactly
     four exhaustive disjoint patterns (w1_pos, w2_pos):
       (0, 0): (m_*, r1, r2, r3, r4)
       (1, 0): (m_*, w1, r2, r3, r4)
       (0, 1): (m_*, w2, r2, r3, r4)
       (1, 2): (m_*, w1, w2, r3, r4)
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


def build_dc_prefix(
    out_path,
    w1_pos=0,
    w2_pos=0,
    force_t=None,
    first_triple="cup",
    core_size=25,
    v0_max=2,
    min_srcs=4,
):
    t0 = time.time()
    _check((w1_pos, w2_pos) in ((0, 0), (1, 0), (0, 1), (1, 2)), f"invalid pattern ({w1_pos}, {w2_pos})")
    _check(first_triple in ("cup", "cap"), f"invalid first_triple={first_triple}")

    states = [
        (h1, h2, h3, h4)
        for h1 in range(4)
        for h2 in range(h1 + 1)
        for h3 in range(h2 + 1)
        for h4 in range(h3 + 1)
    ]
    SK = 35
    s_idx = {h: i for i, h in enumerate(states)}
    p2 = s_idx[(1, 1, 0, 0)] if first_triple == "cup" else s_idx[(2, 0, 0, 0)]

    sc = [{(c + 1, r) for c, ht in enumerate(h) for r in range(1, ht + 1)} for h in states]
    W4 = [i for i, h in enumerate(states) if h[3] >= 1]
    Wlow = [i for i, h in enumerate(states) if h[3] == 0]
    max_corners = [
        [(c, h[c - 1]) for c in range(1, 5) if h[c - 1] > 0 and (c == 4 or h[c] < h[c - 1])]
        for h in states
    ]

    slot_kind = {}
    R_nodes = []
    next_v = SK
    for k in (1, 2, 3, 4):
        if k == w1_pos:
            slot_kind[k] = ("W1", None)
        elif k == w2_pos:
            slot_kind[k] = ("W2", None)
        else:
            slot_kind[k] = ("R", next_v)
            R_nodes.append(next_v)
            next_v += 1
    V_TOT = next_v

    forced_lt = [[False] * V_TOT for _ in range(V_TOT)]
    for i in range(SK):
        for j in range(SK):
            if i != j and sc[i].issubset(sc[j]):
                forced_lt[i][j] = True
        for r in R_nodes:
            forced_lt[i][r] = True
    for j in range(2, V_TOT):
        forced_lt[0][j] = True
        forced_lt[1][j] = True
        if j != p2:
            forced_lt[p2][j] = True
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
            elif i == p2:
                if first_triple == "cup":
                    d = {z for z in d if z[0] <= 3 and z[1] <= 2}
                else:
                    d = {z for z in d if z[0] <= 2 and z[1] <= 3}
            Delta[i][j] = sorted(d)

    cnf = CNF()

    # 1. Activations
    A = [cnf.new_var() for _ in range(V_TOT)]
    cnf.add(A[0])
    cnf.add(A[1])
    cnf.add(A[p2])
    for r in R_nodes:
        cnf.add(A[r])
    add_exact_k(cnf, A[:SK], core_size)
    if force_t is not None:
        add_exact_k(cnf, [A[i] for i in W4], force_t)

    # 2. Cup exceptions W = {w_1 < w_2} = K[-2..-1], S_cup = K \ W
    is_w1 = [cnf.new_var() for _ in range(SK)]
    is_w2 = [cnf.new_var() for _ in range(SK)]
    is_Scup = [cnf.new_var() for _ in range(SK)]
    add_exact_k(cnf, is_w1, 1)
    add_exact_k(cnf, is_w2, 1)
    for i in range(SK):
        cnf.add(-is_w1[i], A[i])
        cnf.add(-is_w2[i], A[i])
        cnf.add(-is_Scup[i], A[i])
        cnf.add(-is_w1[i], -is_w2[i])
        cnf.add(-is_w1[i], -is_Scup[i])
        cnf.add(-is_w2[i], -is_Scup[i])
        cnf.add(-A[i], is_Scup[i], is_w1[i], is_w2[i])
    for a in (0, 1, p2):
        cnf.add(-is_w1[a])
        cnf.add(-is_w2[a])
    add_at_most_k(cnf, [is_Scup[i] for i in W4], 13)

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

    # 3. Order variables O(i, j) + transitivity inside K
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
        return ("V", O_var[(i, j)]) if i < j else ("V", -O_var[(j, i)])

    def force_lt_guarded(guards, i, j):
        st, lit = o_status(i, j)
        if st == "T":
            return
        if st == "F":
            cnf.add(*guards)
        else:
            cnf.add(*guards, lit)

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
                cnf.add(*cl)

    for u in range(SK):
        for v in range(SK):
            if u != v:
                force_lt_guarded([-is_w1[u], -is_w2[v]], u, v)
    for i in range(SK):
        for u in range(SK):
            if i != u:
                force_lt_guarded([-is_Scup[i], -is_w1[u]], i, u)
                force_lt_guarded([-is_Scup[i], -is_w2[u]], i, u)
    is_mstar = [cnf.new_var() for _ in range(SK)]
    add_exact_k(cnf, is_mstar, 1)
    for m in range(SK):
        cnf.add(-is_mstar[m], is_Scup[m])
        for j in range(SK):
            if j != m:
                force_lt_guarded([-is_mstar[m], -is_Scup[j]], j, m)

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

    # 5. Pair labels L[(i, j, z)] inside K
    L = {}
    L_cup = {}
    L_cap = {}
    for i in range(SK):
        for j in range(SK):
            g = G.get((i, j))
            if g is None:
                continue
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

    # 5b. Complete-prefix exact internal corner attainment on K
    for j in range(1, SK):
        for z in max_corners[j]:
            cands = [L[(i, j, z)] for i in range(SK) if (i, j, z) in L]
            cnf.add(-A[j], *cands)

    # 6. Orientations chi + rank growth + exact backward cup/cap attainment on K
    chi = {}

    def get_chi(a, b, c):
        key = tuple(sorted((a, b, c)))
        if key not in chi:
            chi[key] = cnf.new_var()
        return chi[key]

    out_G = [[] for _ in range(V_TOT)]
    out_K = [[] for _ in range(SK)]
    in_K = [[] for _ in range(SK)]
    for i, j in G:
        out_G[i].append(j)
        if i < SK and j < SK:
            out_K[i].append(j)
            in_K[j].append(i)

    valid_triples_all = []
    for p in range(V_TOT):
        for q in out_G[p]:
            for r in out_G[q]:
                if (p, r) in G:
                    valid_triples_all.append((p, q, r))

    for p, q, r in valid_triples_all:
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

    for (i, j, x), v_ij in cup_is.items():
        if x < 2:
            continue
        wits = []
        for t in in_K[i]:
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
        for t in in_K[i]:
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

    # 7. Terminal 5-cup (m_*, s1, s2, s3, s4)
    def slot_choices(k):
        if k == 0:
            return [(m, [-is_mstar[m]]) for m in range(SK)]
        kind, rv = slot_kind[k]
        if kind == "R":
            return [(rv, [])]
        if kind == "W1":
            return [(u, [-is_w1[u]]) for u in range(SK)]
        return [(u, [-is_w2[u]]) for u in range(SK)]

    for k1, k2, k3 in ((0, 1, 2), (1, 2, 3), (2, 3, 4)):
        for n1, g1 in slot_choices(k1):
            for n2, g2 in slot_choices(k2):
                if n2 == n1:
                    continue
                for n3, g3 in slot_choices(k3):
                    if n3 == n1 or n3 == n2:
                        continue
                    cnf.add(*(g1 + g2 + g3), get_chi(n1, n2, n3))

    # 8. Ambient outgoing thresholds U_cup, U_cap + two-color budget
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

    for p, q, r in valid_triples_all:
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

    for v in range(1, SK):
        for x, y in max_corners[v]:
            kc, kp = 6 - x, 6 - y
            if kc <= 5 and kp <= 5:
                for w in out_G[v]:
                    cnf.add(-A[v], -U_cup[kc][(v, w)], -U_cap[kp][(v, w)])

    # 9. Internal 5-cup sources in S_cup >= min_srcs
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
            for t in out_K[j]:
                if (i, t) not in G_scup:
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
        outs = [T[5][(i, j)] for j in out_K[i] if (i, j) in T[5]]
        sv = cnf.new_var()
        src_vars.append(sv)
        cnf.add(-sv, *outs)
        for o in outs:
            cnf.add(-o, sv)
    add_at_least_k(cnf, src_vars, min_srcs)

    # 10. Common-endpoint convex 7-gon exclusion on K U R
    cup3_s = {}
    cap3_s = {}
    for s, a, b in valid_triples_all:
        c = get_chi(s, a, b)
        vu = cnf.new_var()
        cup3_s[(s, a, b)] = vu
        cnf.add(-G[(s, a)], -G[(a, b)], -c, vu)
        vp = cnf.new_var()
        cap3_s[(s, a, b)] = vp
        cnf.add(-G[(s, a)], -G[(a, b)], c, vp)
    cup4_s, cup4_st, cap4_s, cap4_st = {}, {}, {}, {}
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

    # 11. 4-point signotope packets on all ordered quadruples of K U R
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
    out_p = sys.argv[1]
    w1 = int(sys.argv[2])
    w2 = int(sys.argv[3])
    ft = sys.argv[4]
    tval = int(sys.argv[5])
    nv, nc, dt = build_dc_prefix(out_p, w1_pos=w1, w2_pos=w2, force_t=tval, first_triple=ft)
    print(f"[DC-PREFIX] pat=({w1},{w2}) ft={ft} t={tval}: {nv} vars, {nc} clauses, time={dt:.2f}s -> {out_p}")
