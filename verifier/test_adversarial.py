#!/usr/bin/env python3
"""
Adversarial Self-Test Suite for check_lrat (14 hostile test cases + positive control).

Zero `assert` statements (100% immune to PYTHONOPTIMIZE=1 / python3 -O).
Verifies that the compiled C11 pure-RUP LRAT checker accepts a valid pure-RUP proof
(including real bundled proof `lemma54_i` when available) and strictly rejects all
14 crafted hostile/corrupted CNF and LRAT inputs.
"""
import lzma
import os
import subprocess
import sys
import tempfile


def fail(msg):
    raise RuntimeError(f"ADVERSARIAL TEST FAILURE: {msg}")


def run_checker(checker, cnf_bytes, lrat_bytes):
    with tempfile.TemporaryDirectory() as td:
        cnf_p = os.path.join(td, "test.cnf")
        lrat_p = os.path.join(td, "test.lrat")
        with open(cnf_p, "wb") as f:
            f.write(cnf_bytes)
        with open(lrat_p, "wb") as f:
            f.write(lrat_bytes)
        p = subprocess.run([checker, cnf_p, lrat_p], capture_output=True, text=True)
        return p.returncode, (p.stdout + p.stderr).strip()


def expect_reject(checker, name, cnf_bytes, lrat_bytes):
    rc, out = run_checker(checker, cnf_bytes, lrat_bytes)
    if rc == 0:
        fail(f"[{name}] expected REJECT (rc != 0), but checker ACCEPTED: {out}")
    print(f"  [PASS REJECT] {name}: rc={rc} ({out.splitlines()[0] if out else ''})")


def expect_accept(checker, name, cnf_bytes, lrat_bytes):
    rc, out = run_checker(checker, cnf_bytes, lrat_bytes)
    if rc != 0 or "VERIFIED UNSAT (PURE-RUP)" not in out or "rat_steps=0" not in out:
        fail(f"[{name}] expected ACCEPT, got rc={rc}: {out}")
    print(f"  [PASS ACCEPT] {name}: {out.splitlines()[0]}")


def main():
    script_dir = os.path.dirname(os.path.abspath(__file__))
    checker = sys.argv[1] if len(sys.argv) > 1 else os.path.join(script_dir, "check_lrat")
    if not os.path.isfile(checker):
        fail(f"missing compiled checker binary at {checker}")

    # Minimal valid UNSAT CNF: (x1) & (-x1 v x2) & (-x2)
    valid_cnf = b"p cnf 2 3\n1 0\n-1 2 0\n-2 0\n"
    # Valid pure-RUP LRAT: derive (2) via hints 1,2; derive () via hints 4,3
    valid_lrat = b"4 2 0 1 2 0\n5 0 4 3 0\n"

    print("=== ADVERSARIAL SECURITY & SOUNDNESS SUITE FOR check_lrat ===")
    expect_accept(checker, "00_positive_control_toy", valid_cnf, valid_lrat)

    # 1. Bad CNF header (nvars=0)
    expect_reject(checker, "01_bad_cnf_header_zero_vars",
                  b"p cnf 0 1\n1 0\n", valid_lrat)

    # 2. Missing p cnf header
    expect_reject(checker, "02_missing_cnf_header",
                  b"1 0\n-1 2 0\n-2 0\n", valid_lrat)

    # 3. Clause count mismatch
    expect_reject(checker, "03_cnf_clause_count_mismatch",
                  b"p cnf 2 4\n1 0\n-1 2 0\n-2 0\n", valid_lrat)

    # 4. Empty clause in input CNF
    expect_reject(checker, "04_empty_input_clause",
                  b"p cnf 2 2\n1 0\n0\n", b"3 0 2 0\n")

    # 5. Out-of-range variable in CNF
    expect_reject(checker, "05_cnf_var_out_of_range",
                  b"p cnf 2 3\n1 0\n-1 3 0\n-3 0\n", valid_lrat)

    # 6. Genuine RAT step injection (valid RAT clause (-1) on (1 v 2) & (-1 v -2) with negative hint -1)
    rat_cnf = b"p cnf 2 2\n1 2 0\n-1 -2 0\n"
    rat_lrat = b"3 -1 0 -1 0\n4 0 3 1 2 0\n"
    expect_reject(checker, "06_rat_step_strictly_rejected", rat_cnf, rat_lrat)

    # 7. Invalid RUP hint (non-unit clause referenced)
    expect_reject(checker, "07_non_unit_rup_hint",
                  b"p cnf 3 3\n1 2 3 0\n-1 0\n-2 0\n",
                  b"4 0 1 2 3 0\n")

    # 8. Incomplete RUP hints (missing conflict)
    expect_reject(checker, "08_rup_no_conflict",
                  valid_cnf,
                  b"4 2 0 1 0\n5 0 4 3 0\n")

    # 9. Missing empty clause derivation
    expect_reject(checker, "09_missing_empty_clause",
                  valid_cnf,
                  b"4 2 0 1 2 0\n")

    # 10. Truncated LRAT line (missing trailing 0 on hints)
    expect_reject(checker, "10_truncated_lrat_line",
                  valid_cnf,
                  b"4 2 0 1 2 0\n5 0 4 3\n")

    # 11. Use-after-delete (RUP hint references deleted clause)
    expect_reject(checker, "11_use_after_delete_hint",
                  valid_cnf,
                  b"4 d 1 0\n5 2 0 1 2 0\n6 0 5 3 0\n")

    # 12. Out-of-range extension variable in LRAT clause
    expect_reject(checker, "12_lrat_extension_var_rejected",
                  valid_cnf,
                  b"4 2 99 0 1 2 0\n5 0 4 3 0\n")

    # 13. Non-increasing / duplicate clause ID overwrite attempt
    expect_reject(checker, "13_non_increasing_clause_id",
                  valid_cnf,
                  b"2 2 0 1 2 0\n5 0 2 3 0\n")

    # 14. Embedded NUL byte in LRAT proof
    expect_reject(checker, "14_embedded_nul_byte",
                  valid_cnf,
                  b"4 2 0 1 2 0\n5 0\x00 4 3 0\n")

    # Bonus: If bundled real proof lemma54_i.lrat.xz exists, also tamper-test a real proof!
    sample_lrat_xz = os.path.join(script_dir, "sample_proofs", "lemma54_i.lrat.xz")
    if os.path.isfile(sample_lrat_xz):
        sys.path.insert(0, script_dir)
        import enc_lemma54_standalone as l54
        with tempfile.TemporaryDirectory() as td:
            cnf_p = os.path.join(td, "lemma54_i.cnf")
            l54.build_direct_fixed(
                cnf_p, n=22,
                force_cups=((0, 1, 2, 3, 4), (17, 18, 19, 20, 21)),
                max_cup_all=5, max_cap_all=5,
                core_range=(4, 18), core_max_cup=5, core_max_cap=3,
                core_ambient_cap_shift=True,
            )
            cnf_bytes = open(cnf_p, "rb").read()
            raw_lrat = lzma.open(sample_lrat_xz, "rb").read()
            expect_accept(checker, "15_real_lemma54_i_positive", cnf_bytes, raw_lrat)
            lines = raw_lrat.decode("ascii").splitlines()
            for i in range(len(lines) - 1, -1, -1):
                toks = lines[i].split()
                if len(toks) >= 5 and toks[1] == "0":
                    toks = toks[:-2] + ["0"]
                    lines[i] = " ".join(toks)
                    break
            tampered = ("\n".join(lines) + "\n").encode("ascii")
            expect_reject(checker, "16_real_lemma54_i_tampered_hint", cnf_bytes, tampered)

    print("=== ALL ADVERSARIAL CHECKS PASSED (100% REJECTION OF HOSTILE PROOFS) ===")


if __name__ == "__main__":
    main()
