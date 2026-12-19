# Lean 4 Formalization Pilot 1 Report — $C(26, 9, 3)$

**Author:** James S.  
**Date:** 2026-12-19  
**Project Directory:** `lean/`  
**Status:** **Pilot 1 COMPLETE — PAUSED FOR REVIEW**

---

## 1. Environment & Integrity Checks

- **Manifest check:** `sha256sum -c --quiet SHA256_MANIFEST.txt` in `certificates/` → **`MANIFEST OK`** (verified before creating any files and re-verified after build).
- **Toolchain:**
  - `Lean (version 4.19.0, x86_64-unknown-linux-gnu, commit 6caaee842e94, Release)` (pinned in `lean-toolchain`)
  - `Lake version 5.0.0-6caaee8 (Lean version 4.19.0)`
  - `elan 4.5.0 (36ddaff58 2026-11-30)`
  - **External packages / Mathlib:** `packages: []` in `lake-manifest.json` (pure Lean 4.19.0 core `Init` only; zero unverified imports).
- **Transcription check:** `cover39Mem` in `C26Lean/UpperBound.lean` verified 1-to-1 against `certificates/cover_26_9_3_39.txt` (subtracting 1 from each 1-based label) across all 39 blocks.
- **Forbidden construct scan:** 0 occurrences of `sorry`, `admit`, `native_decide`, or custom `axiom` across all 5 `.lean` files.
- **Resource safeguards:** Local WSL execution only, `LEAN_NUM_THREADS=4` (≤ 4 CPU workers), zero cloud/Colab/C24 touches.

---

## 2. Clean Build Results (`lake clean && lake build C26Lean C26Lean.AxiomAudit`)

Saved log: `lean/logs/clean_build_and_axiom_audit.log`.

- **Build status:** `Build completed successfully.` (exit code `0`, 7/7 targets built)
- **Elapsed wall clock time:** `39.19 s` (User: `92.76 s`, System: `2.83 s`, CPU: `243%`)
- **Peak RAM (Maximum resident set size):** `2,241,908 KB` (`~2.14 GiB`)

---

## 3. Exact Formalized Definitions, Theorems & Axiom Lists

### `C26Lean/Defs.lean`
- `abbrev Point := Fin 26`
- `def blockCard (B : Point → Bool) : Nat := ((List.finRange 26).filter B).length`
- `structure Covering26_9_3 (b : Nat)` with `blocks : Fin b → Point → Bool` (allows repeated blocks), `card_eq : ∀ i : Fin b, blockCard (blocks i) = 9`, and `covers : ∀ x y z : Point, x ≠ y → x ≠ z → y ≠ z → ∃ i : Fin b, blocks i x = true ∧ blocks i y = true ∧ blocks i z = true`.
- `C26.blockCard_eq_imp_exists_nodup` — axioms: `[propext]`
- `C26.covers_of_ordered` — axioms: *none*
- `C26.no_covering_zero : ¬ Nonempty (Covering26_9_3 0)` — axioms: *none*
- `C26.Covering26_9_3.pad {b b' : Nat} (C : Covering26_9_3 b) (hle : b ≤ b') : Covering26_9_3 b'` — axioms: `[propext]`
- `C26.no_covering_le_38_of_no_38 (h38 : ¬ Nonempty (Covering26_9_3 38)) {b : Nat} (hb : b ≤ 38) : ¬ Nonempty (Covering26_9_3 b)` — axioms: `[propext]`

### `C26Lean/UpperBound.lean` (Unconditional Upper Bound $C(26, 9, 3) \le 39$)
- `C26.cover39_card_eq : ∀ i : Fin 39, blockCard (cover39Mem i) = 9` — axioms: `[propext, Quot.sound]`
- `C26.cover39_covers_ordered` (24 split-by-first-point pure-kernel `decide` lemmas `checkFirst_0`..`checkFirst_23` + proved checker soundness) — axioms: `[propext, Classical.choice, Quot.sound]`
- `C26.cover39 : Covering26_9_3 39` — axioms: `[propext, Classical.choice, Quot.sound]`
- `C26.exists_covering_39 : Nonempty (Covering26_9_3 39)` — axioms: `[propext, Classical.choice, Quot.sound]`

### `C26Lean/ClosingArithmetic.lean` (Unconditional Arithmetic + Explicitly Labeled Conditional Interface)
- **Unconditional arithmetic (`omega`):**
  - `C26.closing_cut_contradiction (h E : Nat) (hh : h ≤ 4) (hlo : 3 * (26 - h) ≤ E) (hhi : E ≤ 4 * h + 32) : False` — axioms: `[propext, Quot.sound]`
  - `C26.closing_cut_margin (h : Nat) (hh : h ≤ 4) : 4 * h + 32 + 18 ≤ 3 * (26 - h)` — axioms: `[propext, Quot.sound]`
  - `C26.profile_P1_contradiction`, `profile_P2_contradiction`, `profile_P3_P4_contradiction`, `profile_P5_contradiction` — axioms: `[propext, Quot.sound]`
  - `C26.local_cap_audit_equality_forced` (shows `2 ≤ s` forces `s = 2 ∧ h = 4 ∧ w_exc = 0 ∧ sum_k = 2`) — axioms: `[propext, Classical.choice, Quot.sound]`
  - `C26.local_cap_audit_summed` (derives `s ≤ 1` from the `AUDIT_README.md` summed inequalities + `w`-bonus) — axioms: `[propext, Classical.choice, Quot.sound]`
  - `C26.local_cap_audit_per_position` (derives `count4 isRegExtra ≤ 1` directly from per-position `Fin 4` inequalities) — axioms: `[propext, Classical.choice, Quot.sound]`
  - `C26.local_cap_audit_per_position_le2` (derives `count4 isRegExtra = 0` when `h ≤ 2`) — axioms: `[propext, Classical.choice, Quot.sound]`
- **Explicitly labeled conditional closing theorem:**
  - `C26.conditional_closing_contradiction` (proves `False` given `h ≤ 4`, `blockCard isReg = 26 - h`, `e_in x + e_out x = 4`, `e_in x ≤ 1` for regular `x`, and `sum26 ... ≤ 4 * h + 32`) — axioms: `[propext, Quot.sound]`

---

## 4. Remaining Obligations for an Unconditional Kernel-Verified Proof of $C(26, 9, 3) = 39$

Pilot 1 proves unconditionally:
1. `Nonempty (Covering26_9_3 39)` ($C(26, 9, 3) \le 39$),
2. `no_covering_le_38_of_no_38` (padding reduction from $b \le 38$ to $b = 38$), and
3. the closing cut contradiction, local cap (`s ≤ 1`), and conditional interface `conditional_closing_contradiction`.

To discharge `¬ Nonempty (Covering26_9_3 38)` unconditionally in Lean 4, the following milestones remain:
1. **Milestone 2 — Baseline Counting & Link Construction:** From `C : Covering26_9_3 38`, prove $\lambda_{xy} \ge 4$, $r_x \ge 13$, $e(x) = 4 + 8 d_x$, $\sum d_x = 4$ (hence $h = |X| \le 4$ and cut budget $\sum_{x \in D_{13}} e_{\mathrm{out}}(x) \le 4h + 32$), and construct the dual $(25, 8, 2)$-covering link `Link13` for each $x \in D_{13}$.
2. **Milestone 3 — $\mathrm{PG}(2,3)$ Rigidity & Dirty-Block Star Lemma:** Formalize Lemma 2.5 (matrix inverse $A^{-1} = \frac{1}{3}A^T - \frac{1}{12}J$ + mod-3 blocking-set uniqueness on `Fin 13`) and Lemma 3 (Dirty-Block Star Lemma), connecting `PG23Based` links directly to `local_cap_audit_per_position` and `conditional_closing_contradiction` to yield a kernel-verified conditional theorem `PG23Based_all → ¬ Nonempty (Covering26_9_3 38)`.
3. **Milestone 4 — Verified Classification of $(25, 8, 2)$-Coverings on 13 Blocks (Theorem 2):** Formalize Lemmas 2.1 ($\tau(\mathcal{H}) = 4$), 2.2 (Case NL-3), 2.4 (Case L + corrected Claim 1b from `certify_claim1b_all.cpp`), and 2.3 (Case NL-2, including verified symmetry/orbit reduction soundness, completeness, and checked UNSAT/proof-tree certificates inside Lean — no unverified external search output).
4. **Milestone 5 — Final Assembly:** Combine `exists_covering_39`, `¬ Nonempty (Covering26_9_3 38)`, and `no_covering_le_38_of_no_38` into the single unconditional theorem `C(26, 9, 3) = 39`.
