# Lean 4 Formalization Milestone 2/3 Report — Conditional Proof of $C(26, 9, 3) = 39$

**Author:** James S.  
**Date:** 2026-12-19  
**Project Directory:** `lean/` (pure Lean 4.19.0 core `Init`, zero external packages)  
**Status:** **MILESTONE 2/3 COMPLETE — PAUSED FOR REASSESSMENT**

---

## 1. Main Kernel-Verified Result

The entire mathematical argument from `Covering26_9_3 38` through baseline counting, `Link13` construction, `PG(2,3)` rigidity (Lemma 2.5), the Dirty-Block Star Lemma (Lemma 3), the local cap (`eIn C x ≤ 1`), the cut contradiction, and padding (`b ≤ 38`) is now **100% kernel-verified in Lean 4.19.0** as a single conditional theorem:

```lean
theorem C26.conditional_C26_9_3_eq_39 (hClass : Link13Classification) :
    Nonempty (Covering26_9_3 39) ∧ ∀ b : Nat, b ≤ 38 → ¬ Nonempty (Covering26_9_3 b)
```

where the **sole** remaining external mathematical hypothesis is the precisely stated $(25, 8, 2)$ link classification (Theorem 2):

```lean
def C26.Link13Classification : Prop :=
  ∀ L : Link13, IsPG23Based L
```

i.e., every dual $(25, 8, 2)$-covering design on 13 blocks (`25` pairwise-intersecting subsets of `Fin 13`, each of size `≥ 4`, with every block in `Fin 13` belonging to exactly `8` subsets) embeds into `PG(2,3)` via a bijection `Fin 13 ↔ Fin 13` such that every subset contains a line of `PG(2,3)`.

---

## 2. Clean Build & Integrity Metrics

Saved full clean log: `lean/logs/clean_build_and_axiom_audit.log`

- **Command:** `lake clean && LEAN_NUM_THREADS=4 /usr/bin/time -v lake build C26Lean C26Lean.AxiomAudit`
- **Build status:** `Build completed successfully.` (`12/12` targets, exit code `0`)
- **Elapsed wall time:** `37.67 s` (User: `86.22 s`, System: `3.02 s`, CPU: `236%`)
- **Peak RAM (Max RSS):** `2,269,324 KB` (`~2.16 GiB`)
- **Total code size:** `3,015` lines across `10` `.lean` files (`packages: []` in `lake-manifest.json`)
- **Forbidden construct scan:** `0` occurrences of `sorry`, `admit`, `native_decide`, or custom `axiom`
- **Handoff manifest check:** `SHA256SUMS.txt` → `MANIFEST OK` (100% untouched)
- **Axiom audit (`C26Lean/AxiomAudit.lean`):** All 47 audited targets depend **only** on subsets of `[propext, Classical.choice, Quot.sound]` (or no axioms at all).

---

## 3. Module-by-Module Inventory & Axiom Audit

| Module | Lines | Key Verified Results | Axioms |
|---|---:|---|---|
| `C26Lean/Defs.lean` | 113 | `Covering26_9_3`, `blockCard_eq_imp_exists_nodup`, `covers_of_ordered`, `no_covering_zero`, `pad`, `no_covering_le_38_of_no_38` | `∅` / `[propext]` |
| `C26Lean/FinSum.lean` | 405 | Pure-Lean `sumFin`, `countFin`, `sumFin_comm`, `sumFin_bijection`, `eq_of_countFin_eq_one`, `exists_of_countFin_pos` | standard only |
| `C26Lean/UpperBound.lean` | 278 | Explicit 39-block cover from `cover_26_9_3_39.txt`, 24 split-by-first-point `decide` lemmas, `exists_covering_39` | `[propext, Classical.choice, Quot.sound]` |
| `C26Lean/ClosingArithmetic.lean` | 210 | `closing_cut_contradiction`, `closing_cut_margin`, `local_cap_audit_summed`, `local_cap_audit_per_position`, `conditional_closing_contradiction` | `[propext, Quot.sound]` / `+Classical.choice` |
| `C26Lean/Counting.lean` | 446 | Directly from `Covering26_9_3 38`: `pairMult_ge_four`, `eight_mul_deg_eq`, `deg_ge_thirteen`, `pointExc_eq`, `sum_deg_eq_342`, `sum_degExc_eq_four`, `numExc_le_four`, `blockCard_isReg_eq`, `eIn_add_eOut_of_reg`, `cut_budget` | `[propext, Classical.choice, Quot.sound]` |
| `C26Lean/Link13.lean` | 260 | `Link13` structure, `otherPoint`/`idxOfOther` (`Fin 25 ↔ V \ {x}`), `linkBlock` (`Fin 13 ↔ {i | x ∈ B_i}`), `mkLink13`, `mkLink13_deg_eq_pairMult`, `mkLink13_inter_eq_tripleMult` | `[propext, Classical.choice, Quot.sound]` |
| `C26Lean/PG23Rigidity.lean` | 626 | Concrete cyclic `PG(2,3)` (`pg23_line_card`, `pg23_point_deg`, `pg23_inter_eq_one` with **no axioms**), `Link13Classification`, integer inversion `3 * lineMult l₀ + lineExtra l₀ = 7`, `count_singleton_lines`, **Lemma 2.5 (`pg23_rigidity`)**, `inter_eq_one_or_four_of_deg4`, `point_deg_eq_four_add_dirtyExtra`, `count_inA_eq_six` | `∅` / `[propext, Classical.choice, Quot.sound]` |
| `C26Lean/DirtyBlockStar.lean` | 598 | `tripleMult_one_or_four_of_pairExc_zero`, **Lemma 3 + local cap (`regular_eIn_le_one`)**, `conditional_no_covering_38`, **`conditional_C26_9_3_eq_39`** | `[propext, Classical.choice, Quot.sound]` |
| `C26Lean.lean` + `AxiomAudit.lean` | 79 | Root import + 47 `#print axioms` checks | — |

---

## 4. Remaining Work for an Unconditional Kernel-Verified Theorem (Milestone 4 — Not Yet Started)

Only one obligation remains to eliminate the `hClass : Link13Classification` hypothesis and obtain an **unconditional** kernel-verified proof of `C(26, 9, 3) = 39`:

- Prove `theorem link13_classification : Link13Classification` (`∀ L : Link13, IsPG23Based L`) inside Lean 4:
  1. **Lemma 2.1 ($\tau(\mathcal{H}) = 4$):** Eliminate the 9 configurations with $\tau(\mathcal{H}) \le 3$ via verified finite DP bounds.
  2. **Lemma 2.2 (Case NL-3, $|A \cap B| = 3$):** Formalize $m = 7$ (`102 < 105`), $m = 6$ (`14 < 15`), $m = 5, k \ge 2$, and $m = 5, k = 1$ (40 $M$-configurations).
  3. **Lemma 2.4 (Case L & corrected Claim 1b):** Formalize linear seed extensions (Seeds A, B, C) and all 11 excess partitions (Cases 0–10, using the corrected ordering from `certificates/certify_claim1b_all.cpp`).
  4. **Lemma 2.3 (Case NL-2, $|A \cap B| = 2$):** Formalize symmetry/orbit-reduction soundness & completeness and discharge all 4 cases $c \in \{5, 4, 3, 2\}$ via kernel-checked finite search or verified certificates (LRAT / checked proof trees).
