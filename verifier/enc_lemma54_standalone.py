#!/usr/bin/env python3
r"""
Standalone SAT Encoders for Lemma 5.4 (i), (ii), (iii) (pure-RUP LRAT certificate generator).

In any planar point set S in general position with distinct x-coordinates avoiding
a 6-cup, a 6-cap, and a convex 7-gon:
  (i)   At most 13 points both end and start ambient 5-cups.
  (ii)  Any subset K avoiding 5-cups and 5-caps whose rightmost point starts an
        ambient 5-cup has |K| <= 19.
  (iii) Letting N_0 = points ending neither 5-chain, N_2 = points ending both
        5-chains, min(|N_0|, |N_2|) <= 16.
"""
import sys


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


def build_direct_fixed(
    out_path,
    n,
    force_cups=(),
    max_cup_all=5,
    max_cap_all=5,
    core_range=None,
    core_max_cup=None,
    core_max_cap=None,
    core_ambient_cap_shift=False,
):
    """Direct fixed-order signotope encoding on n ordered points 0 < 1 < ... < n-1."""
    cnf = CNF()
    chi = {}
    for i in range(n):
        for j in range(i + 1, n):
            for k in range(j + 1, n):
                chi[(i, j, k)] = cnf.new_var()

    # 1. 4-point signotope axioms on all C(n, 4) quadruples a < b < c < d
    for a in range(n):
        for b in range(a + 1, n):
            for c in range(b + 1, n):
                c_abc = chi[(a, b, c)]
                for d in range(c + 1, n):
                    c_abd = chi[(a, b, d)]
                    c_acd = chi[(a, c, d)]
                    c_bcd = chi[(b, c, d)]
                    cnf.add(c_abc, -c_abd, c_acd)
                    cnf.add(-c_abc, c_abd, -c_acd)
                    cnf.add(c_abc, -c_abd, c_bcd)
                    cnf.add(-c_abc, c_abd, -c_bcd)
                    cnf.add(c_abc, -c_acd, c_bcd)
                    cnf.add(-c_abc, c_acd, -c_bcd)
                    cnf.add(c_abd, -c_acd, c_bcd)
                    cnf.add(-c_abd, c_acd, -c_bcd)

    # 2. Forced ambient cups
    for seq in force_cups:
        for t in range(len(seq) - 2):
            cnf.add(chi[(seq[t], seq[t + 1], seq[t + 2])])

    # 3. Monotone chain-length DP on all n points
    cup_ge = {}
    cap_ge = {}
    for L in range(3, max_cup_all + 1):
        for i in range(n):
            for j in range(i + 1, n):
                cup_ge[(L, i, j)] = cnf.new_var()
    for L in range(3, max_cap_all + 1):
        for i in range(n):
            for j in range(i + 1, n):
                cap_ge[(L, i, j)] = cnf.new_var()

    for i in range(n):
        for j in range(i + 1, n):
            for k in range(j + 1, n):
                c = chi[(i, j, k)]
                cnf.add(-c, cup_ge[(3, j, k)])
                cnf.add(c, cap_ge[(3, j, k)])
                for L in range(3, max_cup_all):
                    cnf.add(-cup_ge[(L, i, j)], -c, cup_ge[(L + 1, j, k)])
                cnf.add(-cup_ge[(max_cup_all, i, j)], -c)
                for L in range(3, max_cap_all):
                    cnf.add(-cap_ge[(L, i, j)], c, cap_ge[(L + 1, j, k)])
                cnf.add(-cap_ge[(max_cap_all, i, j)], c)

    # 3b. Ambient cap-shift for Lemma 5.4(i): every core point p in [lo, hi) ends & starts a 5-cup
    if core_ambient_cap_shift and core_range is not None:
        lo, hi = core_range
        for p in range(lo, hi):
            for q in range(p + 1, n):
                cnf.add(cap_ge[(3, p, q)])
        for q in range(lo, hi):
            for p in range(0, q):
                cnf.add(-cap_ge[(5, p, q)])

    # 4. Core-specific cup/cap limits
    if core_range is not None:
        lo, hi = core_range
        if core_max_cup is not None and core_max_cup < max_cup_all:
            ccup = {}
            for L in range(3, core_max_cup + 1):
                for i in range(lo, hi):
                    for j in range(i + 1, hi):
                        ccup[(L, i, j)] = cnf.new_var()
            for i in range(lo, hi):
                for j in range(i + 1, hi):
                    for k in range(j + 1, hi):
                        c = chi[(i, j, k)]
                        cnf.add(-c, ccup[(3, j, k)])
                        for L in range(3, core_max_cup):
                            cnf.add(-ccup[(L, i, j)], -c, ccup[(L + 1, j, k)])
                        cnf.add(-ccup[(core_max_cup, i, j)], -c)
        if core_max_cap is not None and core_max_cap < max_cap_all:
            ccap = {}
            for L in range(3, core_max_cap + 1):
                for i in range(lo, hi):
                    for j in range(i + 1, hi):
                        ccap[(L, i, j)] = cnf.new_var()
            for i in range(lo, hi):
                for j in range(i + 1, hi):
                    for k in range(j + 1, hi):
                        c = chi[(i, j, k)]
                        cnf.add(c, ccap[(3, j, k)])
                        for L in range(3, core_max_cap):
                            cnf.add(-ccap[(L, i, j)], c, ccap[(L + 1, j, k)])
                        cnf.add(-ccap[(core_max_cap, i, j)], c)

    # 5. Common-endpoint convex 7-gon exclusion on all pairs (s, t)
    cup4_end = {}
    cap4_end = {}
    for s in range(n):
        for c in range(s + 2, n):
            for t in range(c + 1, n):
                cup4_end[(s, c, t)] = cnf.new_var()
                cap4_end[(s, c, t)] = cnf.new_var()
    for s in range(n):
        for b in range(s + 1, n):
            for c in range(b + 1, n):
                c_sbc = chi[(s, b, c)]
                for t in range(c + 1, n):
                    c_bct = chi[(b, c, t)]
                    cnf.add(-c_sbc, -c_bct, cup4_end[(s, c, t)])
                    cnf.add(c_sbc, c_bct, cap4_end[(s, c, t)])

    has_cup4 = {}
    has_cap4 = {}
    has_cup5 = {}
    has_cap5 = {}
    for s in range(n):
        for t in range(s + 3, n):
            has_cup4[(s, t)] = cnf.new_var()
            has_cap4[(s, t)] = cnf.new_var()
            if t - s >= 4:
                has_cup5[(s, t)] = cnf.new_var()
                has_cap5[(s, t)] = cnf.new_var()

    for (s, c, t), v in cup4_end.items():
        cnf.add(-v, has_cup4[(s, t)])
        cnf.add(-cap4_end[(s, c, t)], has_cap4[(s, t)])

    for s in range(n):
        for c in range(s + 2, n):
            for d in range(c + 1, n):
                u4 = cup4_end[(s, c, d)]
                a4 = cap4_end[(s, c, d)]
                for t in range(d + 1, n):
                    ct = chi[(c, d, t)]
                    cnf.add(-u4, -ct, has_cup5[(s, t)])
                    cnf.add(-a4, ct, has_cap5[(s, t)])

    for s in range(n):
        for t in range(s + 4, n):
            cnf.add(-has_cup5[(s, t)], -has_cap4[(s, t)])
            cnf.add(-has_cap5[(s, t)], -has_cup4[(s, t)])

    cnf.write(out_path)
    return cnf.nvars, len(cnf.clauses), chi


def build_lemma54_iii(out_path, k0=17, k2=17, first_triple=None):
    """40-state ambient incoming Ferrers encoder for Lemma 5.4(iii): min(|N_0|, |N_2|) <= 16."""
    n0_states = [(h1, h2, h3, 0) for h1 in range(4) for h2 in range(h1 + 1) for h3 in range(h2 + 1)]
    n2_states = [(4, 1 + g1, 1 + g2, 1 + g3) for g1 in range(4) for g2 in range(g1 + 1) for g3 in range(g2 + 1)]
    _check(len(n0_states) == 20 and len(n2_states) == 20, "expected 20 + 20 Ferrers states")
    states = n0_states + n2_states
    S = 40
    s_idx = {h: i for i, h in enumerate(states)}
    idx_cup = s_idx[(1, 1, 0, 0)]
    idx_cap = s_idx[(2, 0, 0, 0)]
    sc = [{(c + 1, r) for c, ht in enumerate(h) for r in range(1, ht + 1)} for h in states]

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

    chi = {}

    def get_chi(i, j, k):
        key = tuple(sorted((i, j, k)))
        if key not in chi:
            chi[key] = cnf.new_var()
        return chi[key]

    out_G = [[] for _ in range(S)]
    for i, j in G:
        out_G[i].append(j)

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
                    for y1 in range(1, 5):
                        v1 = cap_is.get((p, q, y1))
                        if v1 is None:
                            continue
                        for y2 in range(1, y1 + 1):
                            v2 = cap_is.get((q, r, y2))
                            if v2 is not None:
                                cnf.add(-v1, -v2, c_var)

    cup_min = {}
    cap_min = {}
    for (i, j), g in G.items():
        for thr in (2, 3, 4):
            lvs = [cup_is[(i, j, x)] for x in range(thr, 5) if (i, j, x) in cup_is]
            if len(lvs) == 1:
                cup_min[(i, j, thr)] = lvs[0]
            elif len(lvs) > 1:
                v = cnf.new_var()
                cup_min[(i, j, thr)] = v
                for lv in lvs:
                    cnf.add(-lv, v)
            lvs2 = [cap_is[(i, j, y)] for y in range(thr, 5) if (i, j, y) in cap_is]
            if len(lvs2) == 1:
                cap_min[(i, j, thr)] = lvs2[0]
            elif len(lvs2) > 1:
                v = cnf.new_var()
                cap_min[(i, j, thr)] = v
                for lv in lvs2:
                    cnf.add(-lv, v)

    cup3 = {}
    cap3 = {}
    for p, q, r in valid_triples:
        c = get_chi(p, q, r)
        if (q, r, 2) in cup_min:
            v = cnf.new_var()
            cup3[(p, q, r)] = v
            cnf.add(-G[(p, q)], -G[(q, r)], -c, v)
        if (q, r, 2) in cap_min:
            v = cnf.new_var()
            cap3[(p, q, r)] = v
            cnf.add(-G[(p, q)], -G[(q, r)], c, v)

    cup4_end = {}
    cap4_end = {}
    has_cup4 = {}
    has_cap4 = {}
    has_cup5 = {}
    has_cap5 = {}
    for (s, a, b), v3 in cup3.items():
        for t in out_G[b]:
            if (s, t) not in G or (b, t, 3) not in cup_min:
                continue
            v4 = cup4_end.get((s, b, t))
            if v4 is None:
                v4 = cnf.new_var()
                cup4_end[(s, b, t)] = v4
            cnf.add(-v3, -G[(b, t)], -get_chi(a, b, t), v4)
    for (s, a, b), v3 in cap3.items():
        for t in out_G[b]:
            if (s, t) not in G or (b, t, 3) not in cap_min:
                continue
            v4 = cap4_end.get((s, b, t))
            if v4 is None:
                v4 = cnf.new_var()
                cap4_end[(s, b, t)] = v4
            cnf.add(-v3, -G[(b, t)], get_chi(a, b, t), v4)

    for (s, b, t), v4 in cup4_end.items():
        h4 = has_cup4.get((s, t))
        if h4 is None:
            h4 = cnf.new_var()
            has_cup4[(s, t)] = h4
        cnf.add(-v4, h4)
    for (s, b, t), v4 in cap4_end.items():
        h4 = has_cap4.get((s, t))
        if h4 is None:
            h4 = cnf.new_var()
            has_cap4[(s, t)] = h4
        cnf.add(-v4, h4)

    for (s, b, c), v4 in cup4_end.items():
        for t in out_G[c]:
            if (s, t) not in G or (c, t, 4) not in cup_min:
                continue
            h5 = has_cup5.get((s, t))
            if h5 is None:
                h5 = cnf.new_var()
                has_cup5[(s, t)] = h5
            cnf.add(-v4, -G[(c, t)], -get_chi(b, c, t), h5)
    for (s, b, c), v4 in cap4_end.items():
        for t in out_G[c]:
            if (s, t) not in G or (c, t, 4) not in cap_min:
                continue
            h5 = has_cap5.get((s, t))
            if h5 is None:
                h5 = cnf.new_var()
                has_cap5[(s, t)] = h5
            cnf.add(-v4, -G[(c, t)], get_chi(b, c, t), h5)

    for (s, t), h5 in has_cup5.items():
        h4 = has_cap4.get((s, t))
        if h4 is not None:
            cnf.add(-h5, -h4)
    for (s, t), h5 in has_cap5.items():
        h4 = has_cup4.get((s, t))
        if h4 is not None:
            cnf.add(-h5, -h4)

    out_set = [set(out_G[i]) for i in range(S)]
    for p in range(S):
        op = out_G[p]
        sp = out_set[p]
        for q in op:
            oq = out_G[q]
            sq = out_set[q]
            for r in oq:
                if r not in sp:
                    continue
                g_pq = G[(p, q)]
                g_qr = G[(q, r)]
                c_pqr = get_chi(p, q, r)
                for s in out_G[r]:
                    if s not in sp or s not in sq:
                        continue
                    g_rs = G[(r, s)]
                    c_pqs = get_chi(p, q, s)
                    c_prs = get_chi(p, r, s)
                    c_qrs = get_chi(q, r, s)
                    cnf.add(-g_pq, -g_qr, -g_rs, c_pqr, -c_pqs, c_prs)
                    cnf.add(-g_pq, -g_qr, -g_rs, -c_pqr, c_pqs, -c_prs)
                    cnf.add(-g_pq, -g_qr, -g_rs, c_pqr, -c_pqs, c_qrs)
                    cnf.add(-g_pq, -g_qr, -g_rs, -c_pqr, c_pqs, -c_qrs)
                    cnf.add(-g_pq, -g_qr, -g_rs, c_pqr, -c_prs, c_qrs)
                    cnf.add(-g_pq, -g_qr, -g_rs, -c_pqr, c_prs, -c_qrs)
                    cnf.add(-g_pq, -g_qr, -g_rs, c_pqs, -c_prs, c_qrs)
                    cnf.add(-g_pq, -g_qr, -g_rs, -c_pqs, c_prs, -c_qrs)

    add_at_least_k(cnf, A[:20], k0)
    add_at_least_k(cnf, A[20:], k2)

    cnf.write(out_path)
    return cnf.nvars, len(cnf.clauses), states


if __name__ == "__main__":
    mode = sys.argv[1]
    out_p = sys.argv[2]
    if mode == "54i":
        ncore = int(sys.argv[3]) if len(sys.argv) > 3 else 14
        n = ncore + 8
        nv, nc, _ = build_direct_fixed(
            out_p,
            n=n,
            force_cups=((0, 1, 2, 3, 4), (n - 5, n - 4, n - 3, n - 2, n - 1)),
            max_cup_all=5,
            max_cap_all=5,
            core_range=(4, n - 4),
            core_max_cup=5,
            core_max_cap=3,
            core_ambient_cap_shift=True,
        )
        print(f"[Lemma 5.4(i)] ncore={ncore} (n={n}): {nv} vars, {nc} clauses -> {out_p}")
    elif mode == "54ii":
        ncore = int(sys.argv[3]) if len(sys.argv) > 3 else 20
        n = ncore + 4
        nv, nc, _ = build_direct_fixed(
            out_p,
            n=n,
            force_cups=((ncore - 1, ncore, ncore + 1, ncore + 2, ncore + 3),),
            max_cup_all=5,
            max_cap_all=5,
            core_range=(0, ncore),
            core_max_cup=4,
            core_max_cap=4,
        )
        print(f"[Lemma 5.4(ii)] ncore={ncore} (n={n}): {nv} vars, {nc} clauses -> {out_p}")
    elif mode == "54iii":
        k = int(sys.argv[3]) if len(sys.argv) > 3 else 17
        ft = sys.argv[4] if len(sys.argv) > 4 else "cup"
        nv, nc, _ = build_lemma54_iii(out_p, k0=k, k2=k, first_triple=ft)
        print(f"[Lemma 5.4(iii)] k0=k2={k} first={ft}: {nv} vars, {nc} clauses -> {out_p}")
    else:
        raise ValueError(f"unknown mode: {mode}")
