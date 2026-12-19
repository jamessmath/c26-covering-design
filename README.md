# C(26,9,3) = 39 — A Proposed Computer-Assisted Proof

**James S. · v0.1.0 · Awaiting peer review**

Can 38 blocks of nine points cover all 2,600 triples on 26 points? The [manuscript](PROOF_C26_9_3_EQ_39.md) argues that at least 39 blocks are necessary. The archive includes two examples that attain 39.

**Lean verifies the upper bound unconditionally. Its proof of exactness assumes `Link13Classification`.** The classification is supported by external Python and C++ computations. See [formalization status](FORMALIZATION_STATUS.md) and [audit notes](AUDIT_README.md).

## Why the links matter

Every point in a hypothetical 38-block covering must occur at least 13 times. The 38 blocks provide 342 point occurrences, just four more than the minimum of 338. So at least 22 points occur exactly 13 times. The proposed classification constrains how these points can share blocks. It forces at least 66 excess pair incidences across a partition whose capacity is at most 48.

## Reproduce the checks

On Linux or WSL, run `bash verify.sh` from the repository root with Python 3.10+ and GNU coreutils. For the external classification checks and Lean build, run `bash verify.sh full` with GCC, pthreads and Lean 4.19.0 installed. The script works in a temporary directory. The three saved 38-block attempts are historical examples only.

## Attribution and licensing

James S. used Neon for computational research, drafting and Lean development, and ChatGPT for review, independent checks, corrections and release preparation. AI-assisted review does not constitute peer review. Original software and Lean sources use the [MIT license](LICENSE). Original manuscript and explanatory text use [CC BY 4.0](LICENSE-CC-BY-4.0). See [citation metadata](CITATION.cff).

## 1. Overview

This archive packages the completed **Milestone 2** partial Lean 4 formalization of the covering number $C(26, 9, 3) = 39$, together with the complete mathematical manuscript, both verified 39-block constructions, corrected computational classification certificates, and independent audit replays.

Specifically, the Lean 4 kernel checks—with **zero** `sorry`, `admit`, `native_decide`, custom axioms, or external packages—both:
1. **Unconditional upper bound:** `C26.exists_covering_39 : Nonempty (Covering26_9_3 39)` ($C(26, 9, 3) \le 39$).
2. **Conditional exactness:**
   ```lean
   theorem C26.conditional_C26_9_3_eq_39 (hClass : Link13Classification) :
       Nonempty (Covering26_9_3 39) ∧ ∀ b : Nat, b ≤ 38 → ¬ Nonempty (Covering26_9_3 b)
   ```
   where **`C26.Link13Classification`** (`∀ L : Link13, IsPG23Based L`, i.e., Theorem 2: every dual $(25, 8, 2)$-covering on 13 blocks is $\mathrm{PG}(2,3)$-based) is the **sole** remaining external mathematical hypothesis.

See `FORMALIZATION_STATUS.md` for the explicit boundary between unconditional Lean theorems, conditional Lean theorems, and externally verified computational obligations.

---

## 2. Archive Layout

```text
README.md                        This file (reproduction instructions)
FORMALIZATION_STATUS.md          Unconditional vs. conditional Lean vs. external certificates
PROOF_C26_9_3_EQ_39.md           Complete mathematical proof manuscript
AUDIT_README.md                  Independent computational audit notes & Claim 1b fix
PILOT1_REPORT.md                 Pilot 1 formalization report (upper bound + closing arithmetic)
MILESTONE2_REPORT.md             Milestone 2/3 formalization report (counting + PG(2,3) + Star Lemma)
SHA256SUMS.txt                   SHA-256 manifest of all files in this archive
lean/                            Self-contained Lean 4.19.0 Lake project (3,015 lines, 10 files)
  lean-toolchain                 Pinned to leanprover/lean4:v4.19.0
  lakefile.toml                  Lake build configuration
  lake-manifest.json             Empty package list (packages: [])
  VERSIONS.txt                   Recorded toolchain versions
  C26Lean.lean                   Library root
  C26Lean/                       Lean modules (Defs, FinSum, UpperBound, ClosingArithmetic,
                                 Counting, Link13, PG23Rigidity, DirtyBlockStar, AxiomAudit)
  logs/                          Clean build & #print axioms log
certificates/                    Constructions, corrected C++/Python certificates & independent audit
  cover_26_9_3_39.txt            Verified Z_13-invariant 39-block covering
  cover_39_unstructured.txt      Verified unstructured 39-block covering
  certify_claim1b_all.cpp        Corrected Claim 1b checker (Cases 0..10)
  prove_NL2_orbit.cpp            Exact 2-level orbit-reduced NL-2 certificate generator
  dump_nl2_M.cpp                 Surviving M-configuration dumper + relaxed audit
  nl2_surviving_M.txt            All 6,396 surviving NL-2 M-configurations
  verify_nl2_rest_indep.cpp      Independent standalone NL-2 extension verifier
  audit/                         Independent verification script, independent NL-2 M enumerator,
                                 Claim 1b unified diff, and all replay logs
```

---

## 3. Verification & Reproduction Instructions

### 3.1 Verify File Checksums

From the extracted archive root:

```bash
sha256sum -c SHA256SUMS.txt
```

### 3.2 Reproduce the Clean Lean 4 Build & Complete Axiom Audit

**Prerequisites:** `elan` / Lean `4.19.0` (automatically selected by `lean/lean-toolchain`). No Mathlib download or network access is required once Lean 4.19.0 is installed.

```bash
cd lean
lake clean
LEAN_NUM_THREADS=4 lake build C26Lean C26Lean.AxiomAudit
```

**Expected result:**
- `Build completed successfully.` (exit status `0`, 12/12 targets).
- Typical clean build time on 4 CPU cores: ~35–45 seconds; peak RAM: ~2.2 GiB.
- Every `#print axioms` line in `C26Lean.AxiomAudit` lists **only** subsets of `[propext, Classical.choice, Quot.sound]` (or `does not depend on any axioms`).
- Reference clean build and axiom audit log: `lean/logs/clean_build_and_axiom_audit.log`.

### 3.3 Reproduce the Externally Audited Computational Certificates (Theorem 2)

**Prerequisites:** Python 3.10+ (standard library only) and GCC (`g++` with C++17 and `-pthread`).

Starting from the repository root in a fresh shell:

```bash
cd certificates

# 1. Independent triple-coverage verification of both 39-block covers + Claim 1b witness check
python3 audit/verify.py
python3 verify_all_results.py
python3 verify_20_patterns.py

# 2. Lemma 2.1 (tau(H) = 4), Lemma 2.2 (Case NL-3), Lemma 2.4 (Case L), and Theorem 3 arithmetic audit
python3 check_tau3.py
python3 check_m4_exact.py
python3 certify_theorem2_parts123.py
python3 prove_NL3_k1_finish.py
python3 prove_case_L.py
python3 audit/plane_bridge.py
python3 independent_audit.py

# 3. Corrected Lemma 2.4 / Claim 1b checker (all 11 excess partitions, Cases 0..10 -> 0 solutions)
g++ -O3 -std=c++17 certify_claim1b_all.cpp -o claim
./claim

# 4. Lemma 2.3 (Case NL-2): positive controls, orbit-reduced search (~65s on 4 cores),
#    independent extension verifier on all 6,396 surviving M-configs (~46s),
#    and independent NL-2 M-enumeration audit
g++ -O3 -std=c++17 test_positive_control.cpp -o test_positive_control
./test_positive_control

g++ -O3 -std=c++17 -pthread prove_NL2_orbit.cpp -o prove_NL2_orbit
./prove_NL2_orbit

g++ -O3 -std=c++17 verify_nl2_rest_indep.cpp -o verify_nl2_rest_indep
./verify_nl2_rest_indep

g++ -O3 -std=c++17 audit/independent.cpp -o independent
./independent
```

---

## 4. Literature & Novelty Note

No novelty claim is made without verification against live external covering-design repositories (such as LJCR and Covering Repository). The exhaustive Lean 4 formalization of `Link13Classification` (Milestone 4) has intentionally not been started in this release; see `FORMALIZATION_STATUS.md`.

See [independent review](REVIEW.md) for changes to this copy.
