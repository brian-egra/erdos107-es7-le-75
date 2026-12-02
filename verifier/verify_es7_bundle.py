#!/usr/bin/env python3
"""
Standalone Zero-Dependency Verification Driver for ES(7) <= 75 (Pure-RUP LRAT Corpus).

Zero `assert` statements (100% immune to PYTHONOPTIMIZE=1 / python3 -O).

Capabilities:
  1. `--audit-manifest` (default): Validates structural completeness of all 410 entries in
     `verifier/manifest_410_lrat.json`:
       - Exact counts: 2 M_7(5,6) + 3 Lemma 5.4 + 306 C_7<=47 (all 7 regimes, both cup & cap)
         + 99 D_7<=26 (86 unsplit + 13 exact Boolean cube split leaves covering m60_p1, m61_p1, m62_p1)
       - Exact 16/16 Boolean cube partition audit over (A[2], A[3], A[4], A[5]) for m60_p1, m61_p1, m62_p1
       - Exact 2/2 A[4]-split completeness for Regime B (t=9, 10, cup & cap)
       - Strict rat_steps == 0 and derived_empty == True across all 410 certificates
  2. `--replay-samples`: Compiles `verifier/check_lrat.c` if needed, runs the 17-case adversarial
     security suite (`test_adversarial.py`), deterministically regenerates the CNFs for all 7
     bundled sample proofs covering all 4 theorem components (ALL 2/2 M_7(5,6)<=25, ALL 3/3
     Lemma 5.4(i)-(iii), plus representative C_7<=47 Regime D-c and D_7<=26 proofs), verifies
     bit-for-bit 64-hex SHA-256 equality of every regenerated CNF and decompressed LRAT against
     `manifest_410_lrat.json`, and replays all 7 pure-RUP LRAT proofs through `check_lrat`.
  3. `--verify-encoders`: Regenerates a representative CNF from EVERY subgroup across all
     components (14 distinct encoder configurations) and verifies 100% bit-for-bit 64-hex
     SHA-256 equality against `manifest_410_lrat.json`.
  4. `--full-corpus <dir> [--workers 8]`: Verifies all 410 `.cnf.gz` and `.lrat.gz` files
     (both compressed `.gz` and decompressed raw SHA-256 digests) against
     `manifest_410_lrat.json` and replays all 410 pure-RUP LRAT proofs through `check_lrat`.
"""
import argparse
import gzip
import hashlib
import json
import lzma
import os
import shlex
import shutil
import subprocess
import sys
import tempfile
import time
from concurrent.futures import ProcessPoolExecutor, as_completed

SCRIPT_DIR = os.path.dirname(os.path.abspath(__file__))
PKG_ROOT = os.path.dirname(SCRIPT_DIR)


def require(cond, msg):
    if not cond:
        raise RuntimeError(f"VERIFICATION FAILURE: {msg}")


def sha256_file(path):
    h = hashlib.sha256()
    with open(path, "rb") as f:
        while True:
            b = f.read(1 << 20)
            if not b:
                break
            h.update(b)
    return h.hexdigest()


def ensure_checker(checker_path):
    src = os.path.join(SCRIPT_DIR, "check_lrat.c")
    if os.path.isfile(checker_path) and os.path.getmtime(checker_path) >= os.path.getmtime(src):
        return checker_path
    cmd = [
        "cc", "-std=c11", "-O3", "-Wall", "-Wextra", "-Werror",
        "-Wconversion", "-Wshadow", "-DNDEBUG", src, "-o", checker_path,
    ]
    p = subprocess.run(cmd, capture_output=True, text=True)
    require(p.returncode == 0, f"failed to compile check_lrat.c:\n{p.stdout}\n{p.stderr}")
    return checker_path


def expected_c7_stems():
    stems = set()
    for ft in ("cup", "cap"):
        stems.add(f"regA_u0v0_{ft}_t7")
        for t in range(8, 14):
            stems.add(f"c7_49_c1_{ft}_t{t}")
    for ft in ("cup", "cap"):
        for t in (8, 11, 12, 13):
            stems.add(f"k24_u0_v0_s5_{ft}_t{t}")
        for t in (9, 10):
            stems.add(f"k24_u0_v0_s5_{ft}_t{t}_A4pos")
            stems.add(f"k24_u0_v0_s5_{ft}_t{t}_A4neg")
    stems.add("regCa_u1v1_cup_t7")
    for t in range(8, 15):
        stems.add(f"c7_49_c2a_cup_t{t}")
    for t in range(7, 15):
        stems.add(f"regCa_u1v1_cap_t{t}")
    for sub in ("disj", "eq1", "eq2", "eq3", "eq4"):
        stems.add(f"regCb_{sub}_cup_t7")
        for t in range(8, 15):
            stems.add(f"c2b_{sub}_cup_t{t}")
        for t in range(7, 15):
            stems.add(f"regCb_{sub}_cap_t{t}")
    for ft in ("cup", "cap"):
        for t in range(7, 16):
            stems.add(f"regDa_u2v2_{ft}_t{t}")
    for sub in ("disj", "eq1", "eq2", "eq3", "eq4"):
        for ft in ("cup", "cap"):
            for t in range(7, 16):
                stems.add(f"regDb_{sub}_{ft}_t{t}")
    for pat in ("00", "10", "01", "12"):
        for ft in ("cup", "cap"):
            for t in range(7, 16):
                stems.add(f"regDc_p{pat}_{ft}_t{t}")
    return stems


def audit_boolean_cube_partition(stem_prefix, present_stems):
    """Verify exact 16/16 Boolean cube partition over (A[2], A[3], A[4], A[5])."""
    covered = 0
    for bits in range(16):
        a2 = (bits >> 0) & 1
        a3 = (bits >> 1) & 1
        a4 = (bits >> 2) & 1
        a5 = (bits >> 3) & 1
        vals = [(2, a2), (3, a3), (4, a4), (5, a5)]
        matches = []
        cur = stem_prefix
        for k, v in vals:
            cur += f"_A{k}{'pos' if v else 'neg'}"
            if cur in present_stems:
                matches.append(cur)
        require(len(matches) == 1, f"Boolean cube failure for {stem_prefix} bits={bits:04b}: matches={matches}")
        covered += 1
    require(covered == 16, f"expected 16/16 coverage for {stem_prefix}, got {covered}")


def audit_manifest(manifest):
    certs = manifest["certificates"]
    require(len(certs) == 410, f"expected 410 certificates, got {len(certs)}")
    by_stem = {}
    for c in certs:
        require(c["stem"] not in by_stem, f"duplicate stem {c['stem']}")
        require(c["rat_steps"] == 0, f"nonzero rat_steps in {c['stem']}")
        require(c["derived_empty"] is True, f"empty clause not derived in {c['stem']}")
        require(len(c["cnf_raw_sha256"]) == 64 and len(c["lrat_raw_sha256"]) == 64, f"bad sha256 in {c['stem']}")
        by_stem[c["stem"]] = c

    # 1. M_7(5,6) <= 25 (2) & Lemma 5.4 (3)
    for st in ("m756_26_cup", "m756_26_cap", "lemma54_i", "lemma54_ii", "lemma54_iii_cup"):
        require(st in by_stem, f"missing base certificate {st}")

    # 2. C_7 <= 47 (exact 306)
    exp_c7 = expected_c7_stems()
    require(len(exp_c7) == 306, f"internal c7 count {len(exp_c7)}")
    got_c7 = {c["stem"] for c in certs if c["component"] == "C_7<=47"}
    require(got_c7 == exp_c7, f"C_7 stem mismatch: missing={exp_c7 - got_c7}, extra={got_c7 - exp_c7}")

    # 3. D_7 <= 26 (exact 89 mask/p1 subcases = 86 unsplit + 13 exact Boolean split leaves = 99)
    got_d7 = {c["stem"] for c in certs if c["component"] == "D_7<=26"}
    require(len(got_d7) == 99, f"expected 99 D_7 certificates, got {len(got_d7)}")
    split_bases = {"d7_27_m60_p1", "d7_27_m61_p1", "d7_27_m62_p1"}
    unsplit_count = 0
    for m in range(64):
        pc = bin(m).count("1")
        if pc < 2:
            continue
        b5 = (m >> 5) & 1
        p1s = (1, 2, 3) if (b5 == 1 and pc >= 4) else (0,)
        for p1 in p1s:
            tag = f"m{m}" if p1 == 0 else f"m{m}_p{p1}"
            stem = f"d7_27_{tag}"
            if stem in split_bases:
                audit_boolean_cube_partition(stem, got_d7)
            else:
                require(stem in got_d7, f"missing unsplit D_7 certificate {stem}")
                unsplit_count += 1
    require(unsplit_count == 86, f"expected 86 unsplit D_7 cases, got {unsplit_count}")

    print("=== MANIFEST COMPLETENESS AUDIT PASSED (410/410 PURE-RUP CERTIFICATES) ===")
    print(f"  M_7(5,6) <= 25:        2 certificates")
    print(f"  Lemma 5.4 (i)-(iii):   3 certificates")
    print(f"  C_7 <= 47 (7 regimes): 306 certificates (both first=cup and first=cap)")
    print(f"  D_7 <= 26 (sharp):     99 certificates (86 unsplit + 13 exact 16/16 split leaves)")
    lrat_gz_b = sum(c["lrat_gz_bytes"] for c in certs)
    lrat_raw_b = sum(c["lrat_raw_bytes"] for c in certs)
    print(f"  Total RUP add steps:   {manifest['total_rup_add_steps']:,} (rat_steps={manifest['total_rat_steps']})")
    print(
        f"  Total corpus (820 f.): {manifest['total_compressed_bytes']/1e9:.2f} GB gz / "
        f"{manifest['total_uncompressed_bytes']/1e9:.2f} GB raw "
        f"(LRAT-only: {lrat_gz_b/1e9:.2f} GB gz / {lrat_raw_b/1e9:.2f} GB raw)"
    )
    return by_stem


def regenerate_cnf(cert, out_cnf):
    tokens = shlex.split(cert["regenerate_cmd"])
    require(tokens[0] == "python3", f"unexpected command prefix: {tokens[0]}")
    script_rel = tokens[1]
    script_abs = os.path.join(PKG_ROOT, script_rel)
    require(os.path.isfile(script_abs), f"missing encoder script {script_abs}")
    args = [sys.executable, script_abs]
    replaced = False
    for tok in tokens[2:]:
        if tok == cert["stem"] + ".cnf":
            args.append(out_cnf)
            replaced = True
        else:
            args.append(tok)
    require(replaced, f"could not locate output cnf argument in {cert['regenerate_cmd']}")
    p = subprocess.run(args, capture_output=True, text=True)
    require(p.returncode == 0, f"encoder failed for {cert['stem']}:\n{p.stdout}\n{p.stderr}")
    got_sha = sha256_file(out_cnf)
    require(
        got_sha == cert["cnf_raw_sha256"],
        f"CNF SHA-256 mismatch for {cert['stem']}: got {got_sha}, expected {cert['cnf_raw_sha256']}",
    )
    return got_sha


def replay_bundled_samples(checker, by_stem):
    sample_dir = os.path.join(SCRIPT_DIR, "sample_proofs")
    sample_stems = [
        "m756_26_cup",
        "m756_26_cap",
        "lemma54_i",
        "lemma54_ii",
        "lemma54_iii_cup",
        "regDc_p12_cap_t14",
        "d7_27_m23",
    ]
    print("\n=== BUNDLED SAMPLE PROOF REPLAY (7 PROOFS COVERING ALL 4 COMPONENTS) ===")
    t0 = time.time()
    for st in sample_stems:
        cert = by_stem[st]
        lrat_xz = os.path.join(sample_dir, st + ".lrat.xz")
        require(os.path.isfile(lrat_xz), f"missing bundled proof {lrat_xz}")
        with tempfile.TemporaryDirectory() as td:
            cnf_p = os.path.join(td, st + ".cnf")
            lrat_p = os.path.join(td, st + ".lrat")
            t1 = time.time()
            regenerate_cnf(cert, cnf_p)
            with lzma.open(lrat_xz, "rb") as fi, open(lrat_p, "wb") as fo:
                shutil.copyfileobj(fi, fo)
            lrat_sha = sha256_file(lrat_p)
            require(
                lrat_sha == cert["lrat_raw_sha256"],
                f"LRAT SHA-256 mismatch for {st}: got {lrat_sha}, expected {cert['lrat_raw_sha256']}",
            )
            p = subprocess.run([checker, cnf_p, lrat_p], capture_output=True, text=True)
            out = (p.stdout + p.stderr).strip()
            require(
                p.returncode == 0 and "VERIFIED UNSAT (PURE-RUP)" in out and "rat_steps=0" in out,
                f"check_lrat failed on {st}: rc={p.returncode}\n{out}",
            )
            print(
                f"  [REPLAY PASS] {st:20s} ({cert['component']:12s}) "
                f"CNF+LRAT sha256 MATCH | adds={cert['add_steps']:>9,d} rat=0 ({time.time()-t1:.2f}s)"
            )
    print(f"=== ALL 7/7 BUNDLED SAMPLE PROOFS REGENERATED & REPLAYED IN {time.time()-t0:.2f}s ===")


def verify_all_encoder_subgroups(by_stem):
    subgroups = [
        "m756_26_cup",
        "m756_26_cap",
        "lemma54_i",
        "lemma54_ii",
        "lemma54_iii_cup",
        "regA_u0v0_cup_t7",
        "c7_49_c1_cap_t8",
        "k24_u0_v0_s5_cup_t9_A4pos",
        "regCa_u1v1_cap_t7",
        "c2b_eq2_cup_t8",
        "regDa_u2v2_cup_t7",
        "regDb_eq4_cap_t7",
        "regDc_p12_cap_t14",
        "d7_27_m62_p1_A2pos_A3pos_A4pos_A5pos",
    ]
    print(f"\n=== BIT-FOR-BIT ENCODER REPRODUCIBILITY CHECK ({len(subgroups)} SUBGROUPS) ===")
    t0 = time.time()
    for st in subgroups:
        cert = by_stem[st]
        with tempfile.TemporaryDirectory() as td:
            cnf_p = os.path.join(td, st + ".cnf")
            sha = regenerate_cnf(cert, cnf_p)
            print(f"  [CNF MATCH] {st:38s} sha256={sha[:16]}... ({cert['nvars']}v, {cert['nclauses']}c)")
    print(f"=== ALL {len(subgroups)}/{len(subgroups)} ENCODER SUBGROUPS BIT-FOR-BIT IDENTICAL ({time.time()-t0:.2f}s) ===")


def verify_one_full(args):
    checker, corpus_dir, cert = args
    sd, st = cert["subdir"], cert["stem"]
    cnf_gz = os.path.join(corpus_dir, sd, st + ".cnf.gz")
    lrat_gz = os.path.join(corpus_dir, sd, st + ".lrat.gz")
    if not (os.path.isfile(cnf_gz) and os.path.isfile(lrat_gz)):
        return (st, False, "missing .cnf.gz or .lrat.gz")
    if sha256_file(cnf_gz) != cert["cnf_gz_sha256"] or sha256_file(lrat_gz) != cert["lrat_gz_sha256"]:
        return (st, False, "compressed sha256 mismatch")
    with tempfile.TemporaryDirectory() as td:
        cnf_p = os.path.join(td, "f.cnf")
        lrat_p = os.path.join(td, "f.lrat")
        with gzip.open(cnf_gz, "rb") as fi, open(cnf_p, "wb") as fo:
            shutil.copyfileobj(fi, fo)
        with gzip.open(lrat_gz, "rb") as fi, open(lrat_p, "wb") as fo:
            shutil.copyfileobj(fi, fo)
        if sha256_file(cnf_p) != cert["cnf_raw_sha256"] or sha256_file(lrat_p) != cert["lrat_raw_sha256"]:
            return (st, False, "decompressed raw sha256 mismatch")
        p = subprocess.run([checker, cnf_p, lrat_p], capture_output=True, text=True)
        out = (p.stdout + p.stderr).strip()
        ok = p.returncode == 0 and "VERIFIED UNSAT (PURE-RUP)" in out and "rat_steps=0" in out
        return (st, ok, out)


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--replay-samples", action="store_true", help="Compile checker, run adversarial suite, and replay all 7 bundled proofs")
    ap.add_argument("--verify-encoders", action="store_true", help="Verify bit-for-bit CNF regeneration across all 14 encoder subgroups")
    ap.add_argument("--full-corpus", default=None, help="Path to full 68.37 GB 410-proof corpus directory for complete replay")
    ap.add_argument("--workers", type=int, default=8)
    args = ap.parse_args()

    manifest_path = os.path.join(SCRIPT_DIR, "manifest_410_lrat.json")
    manifest = json.load(open(manifest_path))
    by_stem = audit_manifest(manifest)

    if args.replay_samples or args.full_corpus:
        with tempfile.TemporaryDirectory() as build_td:
            checker = ensure_checker(os.path.join(build_td, "check_lrat"))
            # Run 17-case adversarial suite
            adv_script = os.path.join(SCRIPT_DIR, "test_adversarial.py")
            p = subprocess.run([sys.executable, adv_script, checker], capture_output=True, text=True)
            print("\n" + p.stdout.strip())
            require(p.returncode == 0, f"adversarial suite failed:\n{p.stderr}")

            if args.replay_samples:
                replay_bundled_samples(checker, by_stem)

            if args.full_corpus:
                t0 = time.time()
                jobs = [(checker, args.full_corpus, c) for c in manifest["certificates"]]
                passed = 0
                failed = []
                with ProcessPoolExecutor(max_workers=args.workers) as ex:
                    for fut in as_completed([ex.submit(verify_one_full, j) for j in jobs]):
                        st, ok, msg = fut.result()
                        if ok:
                            passed += 1
                            if passed % 50 == 0 or passed == len(jobs):
                                print(f"  [FULL REPLAY] {passed}/{len(jobs)} verified pure-RUP ({time.time()-t0:.1f}s)", flush=True)
                        else:
                            failed.append((st, msg))
                require(not failed, f"full corpus replay failures: {failed[:5]}")
                print(f"=== FULL 410/410 CORPUS REPLAY PASSED IN {time.time()-t0:.1f}s ===")

    if args.verify_encoders:
        verify_all_encoder_subgroups(by_stem)


if __name__ == "__main__":
    main()
