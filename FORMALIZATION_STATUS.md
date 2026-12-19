# Formalization Status & Integrity Audit — $C(26, 9, 3) = 39$ (v1)

**Author:** James S.  
**Date:** 2026-12-19  
**Toolchain:** Lean 4.19.0 (`leanprover/lean4:v4.19.0`), zero external packages (`packages: []`)

This document explicitly separates:
1. **Unconditional Lean 4 kernel-verified results**,
2. **Conditional Lean 4 kernel-verified results**, and
3. **Externally verified computational obligations** (not yet verified by the Lean kernel).

---

## 1. Unconditional Lean 4 Kernel-Verified Results

All results below are proved unconditionally inside Lean 4.19.0 (`lean/C26Lean/`), with **zero** `sorry`, `admit`, `native_decide`, custom axioms, or external packages. Every theorem depends only on standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) or no axioms at all (verified in `lean/C26Lean/AxiomAudit.lean` and `lean/logs/clean_build_and_axiom_audit.log`).

### 1.1 Core Covering Definitions & Padding (`Defs.lean`)
- `C26.Covering26_9_3 (b : Nat)`: Indexed family `blocks : Fin b → Fin 26 → Bool` (repeated blocks permitted), `card_eq : ∀ i, blockCard (blocks i) = 9`, and ordinary quantified triple coverage `covers : ∀ x y z : Fin 26, x ≠ y → x ≠ z → y ≠ z → ∃ i, blocks i x = true ∧ blocks i y = true ∧ blocks i z = true`.
- `C26.blockCard_eq_imp_exists_nodup`: Proves `blockCard B = k` yields a duplicate-free list of length `k` matching `B` pointwise.
- `C26.covers_of_ordered`: Proves ordered-triple coverage (`a < b < c`) implies unordered quantified coverage.
- `C26.no_covering_zero`: `¬ Nonempty (Covering26_9_3 0)`.
- `C26.Covering26_9_3.pad` and `C26.no_covering_le_38_of_no_38`: Padding `b ≤ b'` and exact reduction of all `b ≤ 38` to `b = 38`.

### 1.2 Explicit Upper Bound: $C(26, 9, 3) \le 39$ (`UpperBound.lean`)
- `C26.cover39_card_eq`: Pure kernel `decide` check that all 39 blocks from `certificates/cover_26_9_3_39.txt` (0-indexed by subtracting 1) have exact cardinality 9.
- `C26.cover39_covers_ordered`, `C26.cover39`, and **`C26.exists_covering_39 : Nonempty (Covering26_9_3 39)`**: 24 split-by-first-point pure-kernel `decide` lemmas (`a = 0, ..., 23`) + proved soundness of the boolean checker implying the ordinary quantified definition `Covering26_9_3.covers`.

### 1.3 Closing Arithmetic & Local Cap (`ClosingArithmetic.lean`)
- `C26.closing_cut_contradiction`: Unconditional `omega` proof that `h ≤ 4`, `3 * (26 - h) ≤ E`, and `E ≤ 4 * h + 32` are incompatible (`closing_cut_margin` proves margin `≥ 18`).
- `C26.local_cap_audit_equality_forced`, `C26.local_cap_audit_summed`, `C26.local_cap_audit_per_position`, `C26.local_cap_audit_per_position_le2`: Pure arithmetic proofs deriving `s ≤ 1` (and `s = 0` for `h ≤ 2`) from the inequalities in `AUDIT_README.md`.
- `C26.conditional_closing_contradiction`: Connects the local cap, regular-point count `26 - h`, and cut budget `≤ 4h + 32` to `False`.

### 1.4 Baseline Counting Directly from `Covering26_9_3 38` (`FinSum.lean`, `Counting.lean`)
- `C26.pairMult_ge_four`: Every distinct pair `{x, y}` occurs in at least 4 blocks.
- `C26.sum_pairMult_eq_eight_deg`, `C26.eight_mul_deg_eq`: `8 * deg C x = 100 + pointExc C x`.
- `C26.deg_ge_thirteen`, `C26.pointExc_eq`: Every point has degree `≥ 13` and `pointExc C x = 4 + 8 * degExc C x`.
- `C26.sum_deg_eq_342`, `C26.sum_degExc_eq_four`: Total degree `342`; exactly `4` excess point incidences.
- `C26.numExc_le_four`, `C26.blockCard_isReg_eq`: At most `4` exceptional points (`h ≤ 4`) and `26 - h` regular points.
- `C26.eIn_add_eOut_of_reg`, `C26.cut_budget`: Every regular point satisfies `eIn C x + eOut C x = 4`, and total excess crossing from regular to exceptional points is `≤ 4 * numExc C + 32`.

### 1.5 Dual Link Construction (`Link13.lean`)
- `C26.Link13`: Structure for a dual $(25, 8, 2)$-covering design on 13 blocks (`25` pairwise-intersecting subsets of `Fin 13`, each of size `≥ 4`, with every block in `Fin 13` belonging to exact `8` subsets; repeated subsets permitted).
- `C26.mkLink13`: Constructs a `Link13` for any degree-13 point `x` in `Covering26_9_3 38`, with exact incidence bridges `mkLink13_deg_eq_pairMult` and `mkLink13_inter_eq_tripleMult`.

### 1.6 Concrete $\mathrm{PG}(2,3)$ & Rigidity — Lemma 2.5 (`PG23Rigidity.lean`)
- Concrete cyclic $\mathrm{PG}(2,3)$ via `{0, 1, 3, 9} mod 13` with pure-kernel `decide` proofs (no axioms) of `pg23_line_card` (= 4), `pg23_point_deg` (= 4), and `pg23_inter_eq_one` (= 1).
- Pure integer inversion `C26.three_mul_lineMult_add_lineExtra`: `3 * lineMult E l₀ + lineExtra E l₀ = 7` for every line `l₀`.
- `C26.count_singleton_lines` and **`C26.pg23_rigidity` (Lemma 2.5)**: Unconditionally from any `PG23Embedding L`, proves the existence of a unique singleton line `L₀` (`lineMult = 1`), 12 doubled lines (`lineMult = 2`), zero extra incidences off `L₀`, and exact 1 extra incidence on each of the 4 dirty points of `L₀`.
- Structural corollaries `C26.inter_eq_one_or_four_of_deg4`, `C26.point_deg_eq_four_add_dirtyExtra`, and `C26.count_inA_eq_six`.

---

## 2. Conditional Lean 4 Kernel-Verified Results

The following theorems in `lean/C26Lean/DirtyBlockStar.lean` are kernel-verified in Lean 4.19.0 **explicitly conditional** on the single external mathematical hypothesis `C26.Link13Classification`:

```lean
def C26.Link13Classification : Prop :=
  ∀ L : Link13, IsPG23Based L
```

- `C26.tripleMult_one_or_four_of_pairExc_zero`: In a 38-block covering whose links satisfy `Link13Classification`, two degree-4 neighbors of a regular point `u` meet in `1` or `4` blocks with `u` (never `2`).
- `C26.regular_eIn_le_one` (**Lemma 3 — Dirty-Block Star Lemma + Local Cap**): Under `Link13Classification`, every regular point `x` satisfies `eIn C x ≤ 1`.
- `C26.conditional_no_covering_38`: `Link13Classification → ¬ Nonempty (Covering26_9_3 38)`.
- **`C26.conditional_C26_9_3_eq_39`**:
  ```lean
  theorem C26.conditional_C26_9_3_eq_39 (hClass : Link13Classification) :
      Nonempty (Covering26_9_3 39) ∧ ∀ b : Nat, b ≤ 38 → ¬ Nonempty (Covering26_9_3 b)
  ```

---

## 3. Externally Verified Computational Obligations (Not Yet Formalized in Lean)

Proving `C26.Link13Classification` inside Lean 4 (Milestone 4) has **not** been started. At present, `Link13Classification` (Theorem 2 in `PROOF_C26_9_3_EQ_39.md`) is established **outside Lean** via mathematical reductions paired with finite C++/Python certificates and independent audits located in `certificates/`:

| Sub-obligation (Theorem 2) | External Evidence in `certificates/` | Audit Status |
|---|---|---|
| **Lemma 2.1 ($\tau(\mathcal{H}) = 4$)** | `check_tau3.py`, `check_m4_exact.py`, `certify_theorem2_parts123.py` (`theorem2_parts123_certificate.log`, `audit/check_tau3.out`, `audit/check_m4_exact.out`) | Replayed and verified (9/9 configurations eliminated). Not yet in Lean. |
| **Lemma 2.2 (Case NL-3: no $|A \cap B| = 3$)** | `independent_audit.py` ($m=7, 6$, and $m=5, k \ge 2$), `prove_NL3_k1_finish.py` ($m=5, k=1$, 40 $M$-configs -> 0 survivors; `nl3_k1_certificate.log`, `audit/prove_NL3_k1_finish.out`) | Replayed and verified. Not yet in Lean. |
| **Lemma 2.4 (Case L & Claim 1b)** | `prove_case_L.py` (3 linear seeds), **corrected** `certify_claim1b_all.cpp` (Cases 0–10 -> 0 solutions; `claim1b_certificate.log`, `audit/change.diff`, `AUDIT_README.md`) | Ordering bug in original Cases 9–10 identified and fixed in audit; all 11 cases verified 0 solutions. Not yet in Lean. |
| **Lemma 2.3 (Case NL-2: no $|A \cap B| = 2$)** | `prove_NL2_orbit.cpp` (`nl2_orbit_certificate.log`), `dump_nl2_M.cpp` + `nl2_surviving_M.txt` (6,396 surviving $M$-configs), `verify_nl2_rest_indep.cpp` (`verify_nl2_rest_indep.log`), `test_positive_control.cpp`, and independent $M$-enumerator `audit/independent.cpp` (`audit/check.log`) | Independent $M$-enumeration confirmed exact set equality (0, 0, 464, 21,680 canonical representatives) and independent extension verifier confirmed 0 extensions across all 6,396 surviving $M$-configs. Not yet in Lean. |

---

## 4. Faithfulness Audit of Formal Definitions

- **Ground set & block size:** `Point := Fin 26` has exact cardinality 26; `blockCard B = 9` is proved (`blockCard_eq_imp_exists_nodup`) to correspond to an exact 9-element duplicate-free subset of `Fin 26`.
- **Triple coverage:** `Covering26_9_3.covers` quantifies over **all** triples `x y z : Fin 26` with `x ≠ y`, `x ≠ z`, `y ≠ z` (unordered, ordinary combinatorial definition).
- **Repeated blocks allowed:** `blocks : Fin b → Point → Bool` is an indexed family rather than a set of blocks, so ruling out `Covering26_9_3 38` rules out repeated-block coverings as well and enables the padding reduction `no_covering_le_38_of_no_38`.
- **Link13 & `PG(2,3)` embedding:** `Link13` represents a multiset of 25 pairwise-intersecting subsets of `Fin 13` (repeated subsets permitted, matching twin lines), each of size `≥ 4`, with every element of `Fin 13` in exactly 8 subsets. Since $\mathrm{PG}(2,3)$ is unique up to isomorphism, embedding into the concrete cyclic model `{0, 1, 3, 9} mod 13` via an arbitrary bijection `Fin 13 ↔ Fin 13` is mathematically equivalent to embedding into any projective plane of order 3.
- **No hidden assumptions:** `C26.Link13Classification` appears solely as an explicit hypothesis parameter on the conditional theorems in `DirtyBlockStar.lean` and is never asserted as an axiom.
