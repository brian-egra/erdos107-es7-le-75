# An Improved Upper Bound for Convex Heptagons: $\mathrm{ES}(7) \le 75$ via Pure-RUP LRAT Certificates

**Author:** Brian Daley (`Egra`, `brian@egra.ai`)

## Main Result

Every set of $75$ points in $\mathbb{R}^2$ in general position (no three collinear) contains $7$ points in convex position:

$$33 \;\le\; \mathrm{ES}(7) \;\le\; 75.$$

This improves Schroeder's September 19, 2026 upper bound $\mathrm{ES}(7) \le 81$ by $6$ full points via the exact decomposition $\mathrm{ES}(7) \le C_7 + D_7 + 2$:

| Quantity | Lower Bound | Prior Bound (Schroeder 2026) | Present Work (Pure-RUP LRAT) | Status |
| :--- | :---: | :---: | :---: | :--- |
| $M_7(5,6) = M_7(6,5)$ | $25$ | $\le 25$ (`native_decide`) | $\le 25$ (`2` proofs) | Sharp ($= 25$) |
| $D_7$ | $26$ | $\le 30$ | $\le 26$ (`99` proofs) | **Sharp ($= 26$, $-4$)** |
| $C_7 = M_7(6,6)$ | $30$ | $\le 49$ | $\le 47$ (`306` proofs) | **Improved ($-2$)** |
| $\mathrm{ES}(7)$ | $33$ | $\le 81$ | **$\le 75$** (`410` proofs) | **Improved ($-6$; open)** |

> **Open Problem Note:** While $D_7 = 26$ is now completely sharp (matching Schroeder's $26$-point lower-bound construction), the Erdős–Szekeres conjecture $\mathrm{ES}(7) = 33$ (and $\mathrm{ES}(k) = 2^{k-2} + 1$ for every $k \ge 7$) remains **open**.

All $410$ propositional unsatisfiability refutations are **100% pure-RUP LRAT (`rat_steps = 0`)** with **zero `native_decide` axioms**, totaling `1,094,507,976` pure-RUP clause additions and `1,698,670,055` deletions (the full `820`-file corpus of `410` CNF + `410` LRAT totals `68.37 GB` compressed / `227.03 GB` raw; LRAT-only totals `60.21 GB` compressed / `190.78 GB` raw).

## Repository Layout

- `paper/main.tex`, `paper/main.pdf`: Complete self-contained manuscript (deterministic 3-pass `pdflatex`, 0 warnings, 0 overfull/underfull boxes).
- `lean/Erdos107ES7Le75.lean`: Standalone zero-import Lean 4.35.0 formalization of arithmetic assembly, Ferrers state counts (`35`, `40`, `41`), 6-clause signotope packet equivalence, $|S| = 48$ A/B/C/D parameter classification (`c7_48_canonical_valid`, `c7_48_parameter_ranges`, including Regime B $t \ge 8$), 5-way C-b/D-b equality interleaving split, 4-pattern Regime D-c enumeration given the complete-prefix order, exact $|R| = 27$ mask bounds, and $16/16$ Boolean-cube split completeness (`m60_p1`, `m61_p1`, `m62_p1`). Zero `sorry`, zero custom `axiom`, zero `native_decide`.
- `verifier/check_lrat.c`: Hardened zero-dependency ISO C11 pure-RUP LRAT checker (`-std=c11 -O3 -Wall -Wextra -Werror -Wconversion -Wshadow -DNDEBUG`, zero `assert`s, strictly rejects RAT steps and extension variables).
- `verifier/enc_m756_standalone.py`, `verifier/enc_lemma54_standalone.py`, `verifier/enc_c7_core.py`, `verifier/enc_c7_c2b.py`, `verifier/enc_c7_dc_prefix.py`, `verifier/enc_d7_ferrers_v2.py`: Deterministic zero-`assert` stdlib Python CNF encoders (`PYTHONOPTIMIZE=1`-immune) reproducing all $410$ CNFs bit-for-bit. *(Stem-naming note: a few Regime A/B/C-a/C-b stems in `manifest_410_lrat.json` retain legacy prefixes `c7_49_c1_*`, `c7_49_c2a_*`, `c2b_*`, and `k24_*`; every stem's exact regime and CNF regeneration command are recorded explicitly in the manifest.)*
- `verifier/manifest_410_lrat.json`: Complete $410$-certificate manifest recording 64-hex SHA-256 digests of every raw and compressed CNF and LRAT file, exact clause/addition/deletion counts, `rat_steps = 0`, `derived_empty = true`, compressed/uncompressed byte sizes, and exact deterministic CNF regeneration commands.
- `verifier/sample_proofs/*.lrat.xz`: $7$ bundled, immediately replayable compressed pure-RUP LRAT proofs (`66 MB` total) covering all four theorem components for `< 20 s` replay:
  - Both $M_7(5,6) \le 25$ proofs (`m756_26_cup`, `m756_26_cap`),
  - All three Lemma 5.4(i)–(iii) proofs (`lemma54_i`, `lemma54_ii`, `lemma54_iii_cup`),
  - Representative $C_7 \le 47$ Regime D-c proof (`regDc_p12_cap_t14`),
  - Representative $D_7 \le 26$ proof (`d7_27_m23`).
- `verifier/test_adversarial.py`: $17$-case adversarial test suite (`00`–`16`) for `check_lrat.c` ($2$ positive controls [minimal toy proof + real `lemma54_i`], $14$ hostile crafted CNF/LRAT inputs, and $1$ single-hint tamper test on `lemma54_i`).
- `verifier/audit_real_planar.py`: Exact rational ($\mathbb{Q}^2$) real-planar soundness & calibration audit (`385/385` base orientation tests, `8/8` calibration SAT at `core_size=12`, `17/17` full-CNF pinned SAT checks against `ETV_30`, `ETV_30_rot180`, `ETV_30_xflip`, and real planar $C_7$/$D_7$ sets; the pinned-SAT audits pin all Ferrers state-activation variables for the Ferrers encodings and all $\binom{n}{3}$ triple orientations for Lemma 5.4(i)–(ii)).
- `verifier/verify_es7_bundle.py`: End-to-end verification driver.
- `SHA256SUMS.txt`: Cryptographic SHA-256 manifest of every file in this package.

## Explicit Trust Boundary

| Layer | What It Certifies | Mechanism |
| :--- | :--- | :--- |
| **Lean 4.35.0 Kernel** | Arithmetic assembly ($\mathrm{ES}(7) \le C_7 + D_7 + 2 \le 75$, $D_7 = 26$, $2+3+306+99 = 410$), Ferrers counts ($35, 40, 41$), 6-clause signotope equivalence, $|S|=48$ A/B/C/D parameter classification & Regime B $t \ge 8$, 5-way C-b/D-b equality interleaving split, 4-pattern D-c enumeration given the complete-prefix order, exact $|R|=27$ mask bounds, and $16/16$ Boolean-cube split partitions | `lean -DwarningAsError=true lean/Erdos107ES7Le75.lean` (zero imports, zero `native_decide`, standard core axioms only) |
| **Independent C11 Pure-RUP Verifier** | All $410$ propositional UNSAT refutations (`1,094,507,976` pure-RUP additions, `rat_steps = 0`) | `verifier/check_lrat.c` + `verifier/test_adversarial.py`; $7/7$ bundled multi-component proofs (`66 MB`) replayed directly; all $410$ indexed in `verifier/manifest_410_lrat.json` with deterministic CNF regeneration |
| **Manuscript & Real-Planar Audits** | Planar geometric reductions (Tóth–Valtr projective reduction, Norin–Yuditsky three-chain bridge, Schroeder residual transfer), dihedral `vflip`/`rot180` effects on endpoint counts, C-a/C-b and D-a/D-b/D-c case splits, $180^\circ$-rotation complete-prefix derivation for Regime D-c, Ferrers/signotope encoder soundness, and Schroeder's $D_7 \ge 26$ lower bound | Complete proofs in `paper/main.pdf` + `verifier/audit_real_planar.py` (`385/385` + `8/8` + `17/17`) |

## Quick Verification (< 35 seconds on a laptop)

1. **Verify package integrity:**
   ```bash
   shasum -a 256 -c SHA256SUMS.txt
   ```

2. **Audit the 410-certificate manifest, compile `check_lrat.c`, run all 17 adversarial tests, verify bit-for-bit CNF regeneration across all 14 encoder subgroups, and replay all 7 bundled pure-RUP LRAT proofs (< 20 s replay):**
   ```bash
   PYTHONDONTWRITEBYTECODE=1 PYTHONOPTIMIZE=1 python3 verifier/verify_es7_bundle.py --replay-samples --verify-encoders
   ```

3. **Run exact rational real-planar soundness audits (zero external dependencies; optionally pass `--solver /path/to/cadical` to also run the 8/8 calibration and 17/17 full-CNF pinned SAT checks):**
   ```bash
   PYTHONDONTWRITEBYTECODE=1 PYTHONOPTIMIZE=1 python3 verifier/audit_real_planar.py
   # Optional full-CNF pinned SAT audit (requires CaDiCaL):
   # PYTHONDONTWRITEBYTECODE=1 PYTHONOPTIMIZE=1 python3 verifier/audit_real_planar.py --solver /path/to/cadical
   ```

4. **Check the standalone Lean 4.35.0 assembly (zero dependencies, zero `native_decide`):**
   ```bash
   lean -DwarningAsError=true lean/Erdos107ES7Le75.lean
   ```

5. **Rebuild the deterministic PDF:**
   ```bash
   cd paper && pdflatex main.tex && pdflatex main.tex && pdflatex main.tex
   ```

## Full 68.37 GB Corpus Reproduction & Replay

The full `820`-file corpus (`410` CNF + `410` LRAT) totals `68.37 GB` compressed / `227.03 GB` raw (LRAT-only: `60.21 GB` compressed / `190.78 GB` raw). For fast standalone verification (`< 20 s` replay), `7` representative LRAT certificates (`66 MB`) covering all four components are bundled directly in `verifier/sample_proofs/`.

All `410` CNFs regenerate bit-for-bit from the bundled Python encoders (`verifier/manifest_410_lrat.json` locks every CNF/LRAT SHA-256 digest and exact addition/deletion count), and every unbundled certificate is reproduced deterministically by running CaDiCaL 3.1.0 on the regenerated CNF and checking the output with `check_lrat`:

```bash
# Example: regenerate any CNF using its `regenerate_cmd` from verifier/manifest_410_lrat.json, then:
cadical -q --lrat --binary=false <stem>.cnf <stem>.lrat
./check_lrat <stem>.cnf <stem>.lrat
```

The complete `68.37 GB` archive is also available on request and can be verified end-to-end (checking compressed `.gz` hashes, decompressed raw CNF/LRAT SHA-256 hashes, and pure-RUP LRAT validity) against `verifier/manifest_410_lrat.json` via:

```bash
PYTHONDONTWRITEBYTECODE=1 PYTHONOPTIMIZE=1 python3 verifier/verify_es7_bundle.py --full-corpus /path/to/es7_corpus --workers 8
```
