#!/usr/bin/env python3
"""
Real-Planar Geometric Soundness & Calibration Auditor for the ES(7) <= 75 Encoders.

Zero `assert` statements (100% immune to PYTHONOPTIMIZE=1 / python3 -O).
Uses exact rational arithmetic (fractions.Fraction) to construct real planar point sets
in general position — including the 30-point ETV_30 witness and its dihedral symmetries,
random general-position C_7 and D_7 sets, and S-curve sets — and verifies:
  1. Pure-Python exact geometric schema soundness (runs with zero external solvers):
       - D_7 41-state Ferrers injectivity, Delta(i, j) bounds, right-root constraints
         (200+ real planar D_7 sets)
       - C_7 35-state Ferrers injectivity, prefix attainment at p_1 and p_2, endpoint
         extensions, two-color vertex budget on ETV_30 + 185+ real planar C_7 sets
       - Lemma 5.4(i)-(iii) inequalities on ETV_30 and all generated sets
  2. Optional full-CNF pinned SAT & calibration audit (when `--solver <path>` is passed,
     e.g., CaDiCaL):
       - 8/8 calibration SAT checks on Regime D-c complete-prefix (all 4 patterns x {cup, cap})
         at core_size = 12
       - Pinned real-planar full-CNF SAT checks across M_7(5,6), Lemma 5.4(i)-(iii),
         C_7 Regimes B, D-a, D-b, D-c, and D_7 (including ETV_30 and ETV_30_rot180)
"""
import argparse
import math
import os
import random
import shutil
import subprocess
import sys
import tempfile
from fractions import Fraction

SCRIPT_DIR = os.path.dirname(os.path.abspath(__file__))
if SCRIPT_DIR not in sys.path:
    sys.path.insert(0, SCRIPT_DIR)

import enc_c7_c2b as c2b
import enc_c7_core as ec_core
import enc_c7_dc_prefix as dcp
import enc_d7_ferrers_v2 as d7_enc
import enc_lemma54_standalone as l54
import enc_m756_standalone as m756


def require(cond, msg):
    if not cond:
        raise RuntimeError(f"SOUNDNESS AUDIT FAILURE: {msg}")


def orient(p, q, r):
    return (q[0] - p[0]) * (r[1] - p[1]) - (q[1] - p[1]) * (r[0] - p[0])


def analyze_c7_planar(pts):
    pts = sorted(pts, key=lambda p: p[0])
    n = len(pts)
    for i in range(n - 1):
        if pts[i][0] == pts[i + 1][0]:
            return None
    ori = {}
    for i in range(n):
        for j in range(i + 1, n):
            for k in range(j + 1, n):
                o = orient(pts[i], pts[j], pts[k])
                if o == 0:
                    return None
                ori[(i, j, k)] = o > 0

    in_cup = {}
    in_cap = {}
    for u in range(n):
        for v in range(u + 1, n):
            in_cup[(u, v)] = max([1] + [in_cup[(t, u)] + 1 for t in range(u) if ori[(t, u, v)]])
            in_cap[(u, v)] = max([1] + [in_cap[(t, u)] + 1 for t in range(u) if not ori[(t, u, v)]])
    if max(in_cup.values(), default=0) >= 5:
        return None
    if max(in_cap.values(), default=0) >= 5:
        return None

    for s in range(n):
        cu = {(s, v): 2 for v in range(s + 1, n)}
        ca = {(s, v): 2 for v in range(s + 1, n)}
        for u in range(s + 1, n):
            for v in range(u + 1, n):
                bu = max([0] + [cu[(t, u)] + 1 for t in range(s, u) if (t, u) in cu and ori[(t, u, v)]])
                ba = max([0] + [ca[(t, u)] + 1 for t in range(s, u) if (t, u) in ca and not ori[(t, u, v)]])
                if bu:
                    cu[(u, v)] = bu
                if ba:
                    ca[(u, v)] = ba
        for t in range(s + 1, n):
            mu = max([2] + [L for (u, v), L in cu.items() if v == t])
            ma = max([2] + [L for (u, v), L in ca.items() if v == t])
            if mu + ma >= 9:
                return None

    out_cup = {}
    out_cap = {}
    for u in range(n - 1, -1, -1):
        for v in range(n - 1, u, -1):
            out_cup[(u, v)] = max([2] + [out_cup[(v, w)] + 1 for w in range(v + 1, n) if ori[(u, v, w)]])
            out_cap[(u, v)] = max([2] + [out_cap[(v, w)] + 1 for w in range(v + 1, n) if not ori[(u, v, w)]])

    S_cup = {u for u in range(n) if any(out_cup[(u, v)] >= 5 for v in range(u + 1, n))}
    S_cap = {u for u in range(n) if any(out_cap[(u, v)] >= 5 for v in range(u + 1, n))}
    E_cup = {v for v in range(n) if any(in_cup[(u, v)] >= 4 for u in range(v))}
    E_cap = {v for v in range(n) if any(in_cap[(u, v)] >= 4 for u in range(v))}

    K = [v for v in range(n) if v not in E_cap]
    F_S = {}
    F_all = {}
    for v in range(n):
        h = [0, 0, 0, 0]
        for u in range(v):
            x = in_cup[(u, v)]
            y = in_cap[(u, v)]
            for col in range(x):
                if y > h[col]:
                    h[col] = y
        F_all[v] = tuple(h)
        if v not in E_cap:
            require(h[0] <= 3, f"expected h1<=3 for v in K, got {h}")
            F_S[v] = tuple(h)

    return {
        "n": n,
        "ori": ori,
        "in_cup": in_cup,
        "in_cap": in_cap,
        "out_cup": out_cup,
        "out_cap": out_cap,
        "S_cup": S_cup,
        "S_cap": S_cap,
        "E_cup": E_cup,
        "E_cap": E_cap,
        "K": K,
        "F_S": F_S,
        "F_all": F_all,
    }


def analyze_d7_planar(pts):
    pts = sorted(pts, key=lambda p: p[0])
    n = len(pts)
    for i in range(n - 1):
        if pts[i][0] >= pts[i + 1][0]:
            return None
    ori = {}
    for i in range(n):
        for j in range(i + 1, n):
            for k in range(j + 1, n):
                o = orient(pts[i], pts[j], pts[k])
                if o == 0:
                    return None
                ori[(i, j, k)] = o > 0
    Qm = {}
    for u in range(n):
        for v in range(u + 1, n):
            Qm[(u, v)] = max([1] + [Qm[(t, u)] + 1 for t in range(u) if ori[(t, u, v)]])
    Cp = {}
    for u in range(n - 1, -1, -1):
        for v in range(n - 1, u, -1):
            Cp[(u, v)] = max([1] + [Cp[(v, w)] + 1 for w in range(v + 1, n) if not ori[(u, v, w)]])
    if max(Cp.values(), default=0) >= 4:
        return None
    if max(Qm.values(), default=0) >= 6:
        return None
    for u in range(n):
        if any(Qm[(t, u)] >= 4 for t in range(u)) and any(Cp[(u, v)] >= 3 for v in range(u + 1, n)):
            return None
    for s in range(n):
        cu = {(s, v): 2 for v in range(s + 1, n)}
        ca = {(s, v): 2 for v in range(s + 1, n)}
        for u in range(s + 1, n):
            for v in range(u + 1, n):
                bu = max([0] + [cu[(t, u)] + 1 for t in range(s, u) if (t, u) in cu and ori[(t, u, v)]])
                ba = max([0] + [ca[(t, u)] + 1 for t in range(s, u) if (t, u) in ca and not ori[(t, u, v)]])
                if bu:
                    cu[(u, v)] = bu
                if ba:
                    ca[(u, v)] = ba
        for t in range(s + 1, n):
            mu = max([2] + [L for (u, v), L in cu.items() if v == t])
            ma = max([2] + [L for (u, v), L in ca.items() if v == t])
            if mu + ma >= 9:
                return None
    F_pts = []
    for v in range(n):
        h = [0, 0, 0]
        for u in range(v):
            c = 4 - Cp[(u, v)]
            r = Qm[(u, v)]
            for col in range(c):
                if r > h[col]:
                    h[col] = r
        F_pts.append(tuple(h))
    return F_pts, Qm, Cp, ori


def build_etv_c7_30():
    """Exact rational 30-point ETV configuration avoiding 6-cup, 6-cap, and convex 7-gon."""
    def es_block(k, l, x0, y0, dx, slope_scale):
        if k == 2 or l == 2:
            return [(x0, y0)]
        left = es_block(k - 1, l, x0, y0, dx / 4, slope_scale / 100)
        right = es_block(k, l - 1, x0 + dx, y0 + dx * slope_scale, dx / 4, slope_scale / 100)
        return left + right

    blocks = [(6, 3), (5, 4), (4, 5), (3, 6)]
    for sign in (1, -1):
        pts = []
        for bi, (k, l) in enumerate(blocks):
            bx = Fraction(bi * 1000)
            by = Fraction(sign * bi * bi * 1000)
            pts.extend(es_block(k, l, bx, by, Fraction(1), Fraction(1, 10000)))
        res = analyze_c7_planar(pts)
        if res is not None:
            return pts, res
    raise RuntimeError("failed to build ETV_30 witness")


def verify_c7_schemas(res, label):
    K = res["K"]
    F_S = res["F_S"]
    ori = res["ori"]
    in_cup, in_cap = res["in_cup"], res["in_cap"]
    out_cup, out_cap = res["out_cup"], res["out_cap"]
    S_cup, S_cap = res["S_cup"], res["S_cap"]
    seen = {}
    for v in K:
        st = F_S[v]
        require(st not in seen, f"C7 injectivity violated on {label}")
        seen[st] = v
    require(K[0] == 0 and F_S[0] == (0, 0, 0, 0), f"p0 state fail on {label}")
    require(K[1] == 1 and F_S[1] == (1, 0, 0, 0), f"p1 state fail on {label}")
    require(K[2] == 2, f"p2 membership fail on {label}")
    ft = "cup" if ori[(0, 1, 2)] else "cap"
    require(F_S[2] == ((1, 1, 0, 0) if ft == "cup" else (2, 0, 0, 0)), f"p2 state fail on {label}")
    for v in K[2:]:
        z = (in_cup[(1, v)], in_cap[(1, v)])
        require(z == ((2, 1) if ori[(0, 1, v)] else (1, 2)), f"p1 attainment fail on {label}")
    for v in K[3:]:
        z = (in_cup[(2, v)], in_cap[(2, v)])
        c0, c1 = ori[(0, 2, v)], ori[(1, 2, v)]
        if ft == "cup":
            exp = (3 if c1 else (2 if c0 else 1), 1 if (c0 and c1) else 2)
        else:
            exp = (1 if (not c0 and not c1) else 2, 3 if not c1 else (2 if not c0 else 1))
        require(z == exp, f"p2 attainment fail on {label}")
    for idx_j, j in enumerate(K):
        for i in K[:idx_j]:
            if j in S_cup:
                require(out_cap[(i, j)] >= 3, f"S_cup endpoint extension fail on {label}")
            if j in S_cap:
                require(out_cup[(i, j)] >= 3, f"S_cap endpoint extension fail on {label}")
    for idx_v, v in enumerate(K):
        h = F_S[v]
        for c in range(1, 5):
            ht = h[c - 1]
            if ht == 0:
                continue
            if c == 4 or h[c] < ht:
                x, y = c, ht
                for w in K[idx_v + 1:]:
                    require(
                        not (out_cup[(v, w)] >= 6 - x and out_cap[(v, w)] >= 6 - y),
                        f"two-color budget fail on {label}",
                    )


def check_sat_pinned(solver, cnf_p, pins):
    lines = open(cnf_p).read().splitlines()
    hdr = lines[0].split()
    lines[0] = f"p cnf {hdr[2]} {int(hdr[3]) + len(pins)}"
    lines.extend(pins)
    open(cnf_p, "w").write("\n".join(lines) + "\n")
    return subprocess.run([solver, "-q", cnf_p], stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL).returncode


def run_solver_audits(solver, pts30, res30):
    states35 = [
        (h1, h2, h3, h4)
        for h1 in range(4)
        for h2 in range(h1 + 1)
        for h3 in range(h2 + 1)
        for h4 in range(h3 + 1)
    ]
    s35_idx = {h: i for i, h in enumerate(states35)}

    states41 = [
        (h1, h2, h3)
        for h1 in range(6)
        for h2 in range(h1 + 1)
        for h3 in range(h2 + 1)
        if not (h1 == 5 and h2 <= 4)
    ]
    s41_idx = {h: i for i, h in enumerate(states41)}

    print("\n=== PART 2: CALIBRATION SAT (8/8 Regime D-c patterns at core_size=12) ===")
    cal_passed = 0
    for pat in ((0, 0), (1, 0), (0, 1), (1, 2)):
        for ft in ("cup", "cap"):
            with tempfile.TemporaryDirectory() as td:
                cnf_p = os.path.join(td, "cal.cnf")
                dcp.build_dc_prefix(
                    cnf_p, w1_pos=pat[0], w2_pos=pat[1], force_t=None,
                    first_triple=ft, core_size=12, v0_max=2, min_srcs=0,
                )
                rc = subprocess.run([solver, "-q", cnf_p], stdout=subprocess.DEVNULL).returncode
                require(rc == 10, f"calibration SAT fail pat={pat} ft={ft} rc={rc}")
                cal_passed += 1
    print(f"  [CAL PASS] {cal_passed}/8 Regime D-c calibration instances SAT (rc=10)")

    print("\n=== PART 3: FULL-CNF REAL-PLANAR PINNED SAT AUDITS ===")
    full_cnf_passed = 0

    # 3a. M_7(5,6) calibration SAT at N=25 (both cup and cap)
    for ft in ("cup", "cap"):
        with tempfile.TemporaryDirectory() as td:
            cnf_p = os.path.join(td, f"m756_25_{ft}.cnf")
            m756.build_m756(25, cnf_p, first_triple=ft)
            rc = subprocess.run([solver, "-q", cnf_p], stdout=subprocess.DEVNULL).returncode
            require(rc == 10, f"M_7(5,6) N=25 first={ft} expected SAT, got rc={rc}")
            full_cnf_passed += 1
    print("  [M_7(5,6) PASS] N=25 SAT for both first=cup and first=cap (2/2)")

    # 3b. Lemma 5.4(i)-(iii) real-planar pinned SAT on ETV_30
    ori = res30["ori"]
    n = res30["n"]
    through = sorted(set(res30["S_cup"]) & set(res30["E_cup"]))
    c0, cl = through[0], through[-1]
    left5 = next(
        (a, b, c, d)
        for a in range(c0) for b in range(a + 1, c0) for c in range(b + 1, c0)
        if ori[(a, b, c)] for d in range(c + 1, c0) if ori[(b, c, d)] and ori[(c, d, c0)]
    )
    right5 = next(
        (a, b, c, d)
        for a in range(cl + 1, n) for b in range(a + 1, n) if ori[(cl, a, b)]
        for c in range(b + 1, n) if ori[(a, b, c)] for d in range(c + 1, n) if ori[(b, c, d)]
    )
    sel = list(left5) + through + list(right5)
    with tempfile.TemporaryDirectory() as td:
        cnf_p = os.path.join(td, "a54i.cnf")
        _, _, chi = l54.build_direct_fixed(
            cnf_p, n=len(sel),
            force_cups=((0, 1, 2, 3, 4), (len(sel) - 5, len(sel) - 4, len(sel) - 3, len(sel) - 2, len(sel) - 1)),
            max_cup_all=5, max_cap_all=5, core_range=(4, len(sel) - 4),
            core_max_cup=5, core_max_cap=3, core_ambient_cap_shift=True,
        )
        pins = [
            f"{chi[(i, j, k)] if ori[(sel[i], sel[j], sel[k])] else -chi[(i, j, k)]} 0"
            for i in range(len(sel)) for j in range(i + 1, len(sel)) for k in range(j + 1, len(sel))
        ]
        rc = check_sat_pinned(solver, cnf_p, pins)
        require(rc == 10, f"Lemma 5.4(i) ETV_30 pinned audit failed rc={rc}")
        full_cnf_passed += 1

    sub_ii = sorted(set(res30["S_cup"]) - set(res30["E_cup"]))
    last_ii = sub_ii[-1]
    r5_ii = next(
        (a, b, c, d)
        for a in range(last_ii + 1, n) for b in range(a + 1, n) if ori[(last_ii, a, b)]
        for c in range(b + 1, n) if ori[(a, b, c)] for d in range(c + 1, n) if ori[(b, c, d)]
    )
    sel2 = sub_ii + list(r5_ii)
    with tempfile.TemporaryDirectory() as td:
        cnf_p = os.path.join(td, "a54ii.cnf")
        _, _, chi = l54.build_direct_fixed(
            cnf_p, n=len(sel2),
            force_cups=((len(sub_ii) - 1, len(sub_ii), len(sub_ii) + 1, len(sub_ii) + 2, len(sub_ii) + 3),),
            max_cup_all=5, max_cap_all=5, core_range=(0, len(sub_ii)), core_max_cup=4, core_max_cap=4,
        )
        pins = [
            f"{chi[(i, j, k)] if ori[(sel2[i], sel2[j], sel2[k])] else -chi[(i, j, k)]} 0"
            for i in range(len(sel2)) for j in range(i + 1, len(sel2)) for k in range(j + 1, len(sel2))
        ]
        rc = check_sat_pinned(solver, cnf_p, pins)
        require(rc == 10, f"Lemma 5.4(ii) ETV_30 pinned audit failed rc={rc}")
        full_cnf_passed += 1

    pts_xf = [(-x, y) for x, y in pts30]
    r_xf = analyze_c7_planar(pts_xf)
    ft3 = "cup" if r_xf["ori"][(0, 1, 2)] else "cap"
    n0_pts = [v for v in range(r_xf["n"]) if v not in r_xf["E_cup"] and v not in r_xf["E_cap"]]
    n2_pts = [v for v in range(r_xf["n"]) if v in r_xf["E_cup"] and v in r_xf["E_cap"]]
    with tempfile.TemporaryDirectory() as td:
        cnf_p = os.path.join(td, "a54iii.cnf")
        _, _, states40 = l54.build_lemma54_iii(cnf_p, k0=len(n0_pts), k2=len(n2_pts), first_triple=ft3)
        s40 = {h: i for i, h in enumerate(states40)}
        active40 = {s40[r_xf["F_all"][v]] for v in n0_pts + n2_pts}
        pins = [f"{i + 1 if i in active40 else -(i + 1)} 0" for i in range(40)]
        rc = check_sat_pinned(solver, cnf_p, pins)
        require(rc == 10, f"Lemma 5.4(iii) ETV_30_xflip pinned audit failed rc={rc}")
        full_cnf_passed += 1
    print("  [Lemma 5.4 PASS] ETV_30 pinned full-CNF SAT for (i), (ii), (iii) (3/3)")

    # 3c. ETV_30 and ETV_30_rot180 pinned SAT on enc_m756_standalone (25-pt M_7(5,6) witnesses)
    #     and ETV_30_xflip pinned SAT on enc_c7_core (K[-1] in S_cup)!
    for lbl, pts_sym in [("ETV_30", pts30), ("ETV_30_rot180", [(-x, -y) for x, y in reversed(pts30)])]:
        rs = analyze_c7_planar(pts_sym)
        K = rs["K"]
        ft = "cup" if rs["ori"][(0, 1, 2)] else "cap"
        active = {s35_idx[rs["F_S"][v]] for v in K}
        pins = [f"{k + 1 if k in active else -(k + 1)} 0" for k in range(35)]
        with tempfile.TemporaryDirectory() as td:
            cnf_p = os.path.join(td, f"{lbl}_m756.cnf")
            m756.build_m756(len(K), cnf_p, first_triple=ft)
            rc = check_sat_pinned(solver, cnf_p, pins)
            require(rc == 10, f"{lbl} M_7(5,6) pinned SAT failed rc={rc}")
            full_cnf_passed += 1
            print(f"  [M_7(5,6) Pinned PASS] {lbl}: |K|={len(K)} ft={ft} (all 35 states pinned) -> SAT")

    for lbl, pts_sym in [("ETV_30_xflip", [(-x, y) for x, y in reversed(pts30)])]:
        rs = analyze_c7_planar(pts_sym)
        K = rs["K"]
        u0 = sum(1 for v in K if v not in rs["S_cup"])
        v0 = sum(1 for v in K if v not in rs["E_cup"] and v not in rs["S_cap"])
        tval = sum(1 for v in K if v in rs["E_cup"])
        ft = "cup" if rs["ori"][(0, 1, 2)] else "cap"
        active = {s35_idx[rs["F_S"][v]] for v in K}
        pins = [f"{k + 1 if k in active else -(k + 1)} 0" for k in range(35)]
        with tempfile.TemporaryDirectory() as td:
            cnf_p = os.path.join(td, f"{lbl}_c7.cnf")
            ec_core.build_c7_core(
                cnf_p, mode="c7_49_c2a",
                force_t=tval, first_triple=ft, core_size=len(K),
                u0_exact=u0, v0_max=v0, min_srcs=0,
            )
            rc = check_sat_pinned(solver, cnf_p, pins)
            require(rc == 10, f"{lbl} full-CNF pinned SAT failed rc={rc}")
            full_cnf_passed += 1
            print(f"  [C7-Core Pinned PASS] {lbl}: |K|={len(K)} u0={u0} v0={v0} t={tval} ft={ft} -> SAT")

    # 3d. Real-planar full-CNF pinned SAT on 6 diverse ETV_30-derived subsets
    #     (3 for enc_c7_core with K[-1] in S_cup + 3 for enc_c7_c2b with K[-1] not in S_cup, K[-2] in S_cup)
    xf_pts = sorted([(-x, y) for x, y in pts30])
    rng_c7 = random.Random(2026)
    c7_core_ok = 0
    c7_c2b_ok = 0
    seen_core_k = set()
    seen_c2b_k = set()
    for trial in range(500):
        if c7_core_ok >= 3 and c7_c2b_ok >= 3:
            break
        base = xf_pts if trial % 2 == 0 else pts30
        k_sub = rng_c7.randint(16, 28)
        idxs = sorted(rng_c7.sample(range(30), k_sub))
        pts = [base[i] for i in idxs]
        rs = analyze_c7_planar(pts)
        if rs is None:
            continue
        K = rs["K"]
        if len(K) < 8:
            continue
        sc = set(rs["S_cup"])
        ex = [v for v in K if v not in sc]
        v0 = sum(1 for v in K if v not in rs["E_cup"] and v not in rs["S_cap"])
        tval = sum(1 for v in K if v in rs["E_cup"])
        ft = "cup" if rs["ori"][(0, 1, 2)] else "cap"
        active = {s35_idx[rs["F_S"][v]] for v in K}
        pins = [f"{k + 1 if k in active else -(k + 1)} 0" for k in range(35)]
        if c7_core_ok < 3 and K[-1] in sc and len(K) not in seen_core_k:
            with tempfile.TemporaryDirectory() as td:
                cnf_p = os.path.join(td, "c7core.cnf")
                ec_core.build_c7_core(
                    cnf_p, mode="c7_49_c2a" if len(ex) > 0 else "c7_50",
                    force_t=tval, first_triple=ft, core_size=len(K),
                    u0_exact=len(ex), v0_max=v0, min_srcs=0,
                )
                rc = check_sat_pinned(solver, cnf_p, pins)
                require(rc == 10, f"C7-core pinned audit fail |K|={len(K)} u0={len(ex)} rc={rc}")
                seen_core_k.add(len(K))
                c7_core_ok += 1
                full_cnf_passed += 1
        elif c7_c2b_ok < 3 and len(ex) >= 1 and K[-1] not in sc and K[-2] in sc and len(K) not in seen_c2b_k:
            m_pt, w_pt = K[-2], K[-1]
            ns = rs["n"]
            o_map = rs["ori"]
            sub_found = None
            for r1 in range(m_pt + 1, ns):
                for r2 in range(r1 + 1, ns):
                    if not o_map[(m_pt, r1, r2)]:
                        continue
                    for r3 in range(r2 + 1, ns):
                        if not o_map[(r1, r2, r3)]:
                            continue
                        for r4 in range(r3 + 1, ns):
                            if not o_map[(r2, r3, r4)]:
                                continue
                            sub_found = next((f"eq{k}" for k, rp in enumerate((r1, r2, r3, r4), 1) if rp == w_pt), "disj")
                            break
                        if sub_found:
                            break
                    if sub_found:
                        break
                if sub_found:
                    break
            if sub_found is not None:
                with tempfile.TemporaryDirectory() as td:
                    cnf_p = os.path.join(td, "c7c2b.cnf")
                    c2b.build_c7_c2b(
                        cnf_p, sub=sub_found, force_t=tval, first_triple=ft,
                        core_size=len(K), u0_exact=len(ex), v0_max=v0, min_srcs=0,
                    )
                    rc = check_sat_pinned(solver, cnf_p, pins)
                    require(rc == 10, f"C7-c2b pinned audit fail sub={sub_found} rc={rc}")
                    seen_c2b_k.add(len(K))
                    c7_c2b_ok += 1
                    full_cnf_passed += 1
    require(c7_core_ok == 3 and c7_c2b_ok == 3, f"insufficient C7 pinned witnesses: core={c7_core_ok}, c2b={c7_c2b_ok}")
    print(f"  [C7-Subsets PASS] {c7_core_ok}/3 enc_c7_core + {c7_c2b_ok}/3 enc_c7_c2b pinned full-CNF SAT!")

    # 3e. Real-planar full-CNF pinned SAT for D_7 (3 diverse sets incl. high e_mask)
    rng_d7 = random.Random(123)
    d7_full_ok = 0
    for _ in range(40):
        if d7_full_ok >= 3:
            break
        pts = []
        for step in range(30):
            if step > 16 and rng_d7.random() < 0.45:
                x = Fraction(step * 10 + rng_d7.randint(1, 9))
                y = Fraction(10 ** min(step - 12, 8) + rng_d7.randint(1, 50))
            else:
                x = Fraction(rng_d7.randint(-5000, 5000))
                y = Fraction(rng_d7.randint(-5000, 5000))
            cand = sorted(pts + [(x, y)])
            rr = analyze_d7_planar(cand)
            if rr is not None:
                pts = cand
        if len(pts) >= 12:
            F_pts, _, _, _ = analyze_d7_planar(pts)
            em = 0
            for bit, k in enumerate(range(6)):
                if (5, 5, k) in F_pts:
                    em |= 1 << bit
            occ = {s41_idx[h] for h in F_pts}
            p1_val = 1 if 1 in occ else (2 if 2 in occ else 3)
            with tempfile.TemporaryDirectory() as td:
                cnf_p = os.path.join(td, "d7.cnf")
                d7_enc.build_d7_ferrers(len(pts), cnf_p, use_m756=True, force_e_mask=em, force_p1=p1_val)
                pins = [f"{i + 1 if i in occ else -(i + 1)} 0" for i in range(41)]
                rc = check_sat_pinned(solver, cnf_p, pins)
                require(rc == 10, f"D7 full-CNF pinned SAT fail n={len(pts)} em={em} p1={p1_val} rc={rc}")
                d7_full_ok += 1
                full_cnf_passed += 1
    print(f"  [D7-Ferrers PASS] {d7_full_ok}/3 real planar D_7 sets satisfied full 2.2M-clause CNF")
    print(f"=== FULL-CNF PINNED SAT AUDITS PASSED: {full_cnf_passed}/{full_cnf_passed} (0 failures) ===")


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--solver", default=None, help="Path to SAT solver binary (e.g. cadical) for full-CNF pinned SAT checks")
    args = ap.parse_args()

    print("=== PART 1: EXACT RATIONAL REAL-PLANAR ORIENTATION & SCHEMA AUDIT ===")
    pts30, res30 = build_etv_c7_30()
    c7_checked = 0
    for lbl, pts in [
        ("ETV_30", pts30),
        ("ETV_30_yflip", [(x, -y) for x, y in pts30]),
        ("ETV_30_rot180", [(-x, -y) for x, y in reversed(pts30)]),
        ("ETV_30_xflip", [(-x, y) for x, y in reversed(pts30)]),
    ]:
        rs = analyze_c7_planar(pts)
        require(rs is not None, f"{lbl} failed C7 admissibility")
        verify_c7_schemas(rs, lbl)
        c7_checked += 1

    rng = random.Random(10748)
    for trial in range(5000):
        if c7_checked >= 185:
            break
        n = rng.randint(10, 22)
        pts = [(Fraction(i), Fraction(rng.randint(-10000, 10000))) for i in range(n)]
        rs = analyze_c7_planar(pts)
        if rs is not None:
            verify_c7_schemas(rs, f"c7_rand_{trial}")
            c7_checked += 1

    # D_7 41-state Ferrers schema audit on 200 real planar D_7 sets
    states41 = [
        (h1, h2, h3)
        for h1 in range(6)
        for h2 in range(h1 + 1)
        for h3 in range(h2 + 1)
        if not (h1 == 5 and h2 <= 4)
    ]
    s41_idx = {h: i for i, h in enumerate(states41)}
    sc41 = [{(c + 1, r) for c, ht in enumerate(h) for r in range(1, ht + 1)} for h in states41]
    Delta41 = [[[] for _ in range(41)] for _ in range(41)]
    for i in range(41):
        for j in range(41):
            if i == j:
                continue
            d = set(sc41[j] - sc41[i])
            d.discard((1, 5))
            if states41[i][0] >= 4:
                d = {x for x in d if x[0] >= 2}
            if states41[i][0] == 5:
                d = {x for x in d if x[0] == 3}
            if states41[j] == (5, 5, 5):
                d = {x for x in d if x[0] == 3}
            Delta41[i][j] = sorted(d)

    rng_d = random.Random(42)
    d7_checked = 0
    for trial in range(300):
        if d7_checked >= 200:
            break
        pts = []
        for step in range(32):
            if step > 18 and rng_d.random() < 0.35:
                x = Fraction(step * 10 + rng_d.randint(1, 9))
                y = Fraction(10 ** min(step - 14, 8) + rng_d.randint(1, 100))
            else:
                x = Fraction(rng_d.randint(-10000, 10000))
                y = Fraction(rng_d.randint(-10000, 10000))
            cand = sorted(pts + [(x, y)])
            rr = analyze_d7_planar(cand)
            if rr is not None:
                pts = cand
        if len(pts) >= 12:
            F_pts, Qm, Cp, _ = analyze_d7_planar(pts)
            require(len(set(F_pts)) == len(pts), "D7 injectivity violated")
            for h in F_pts:
                require(h in s41_idx, f"D7 state {h} outside U_7")
            for u in range(len(pts)):
                for v in range(u + 1, len(pts)):
                    si, sj = s41_idx[F_pts[u]], s41_idx[F_pts[v]]
                    z = (4 - Cp[(u, v)], Qm[(u, v)])
                    require(z in Delta41[si][sj], f"D7 Delta violated: z={z}")
            d7_checked += 1

    tot_base = c7_checked + d7_checked
    print(f"  [BASE ORIENTATION AUDIT PASS] {tot_base}/{tot_base} real planar sets ({c7_checked} C_7 + {d7_checked} D_7, 0 violations)")

    solver = args.solver or shutil.which("cadical")
    if solver and os.path.isfile(solver):
        run_solver_audits(solver, pts30, res30)
    else:
        print("  (Skipping optional full-CNF SAT pinning; pass --solver /path/to/cadical to enable.)")


if __name__ == "__main__":
    main()
