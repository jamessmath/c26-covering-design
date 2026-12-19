import C26Lean.Defs

/-!
# Closing Arithmetic Contradiction and Local Cap (Pilot 1)

Formalizes:
1. The unconditional closing arithmetic contradiction (`omega`): for `h ≤ 4` and cut size `E`,
   `3 * (26 - h) ≤ E` and `E ≤ 4 * h + 32` are incompatible (with explicit margin `≥ 18`).
2. The local cap `s ≤ 1` (and `s = 0` for `h ≤ 2`) directly from the exact inequalities
   in `AUDIT_README.md`, proved in both summed form and indexed `Fin 4` dirty-block form.
3. Explicitly labeled **conditional** theorems connecting the local cap and cut budget
   to a contradiction (depending on the link-rigidity / dirty-block hypotheses to be
   discharged in later milestones).
-/

namespace C26

/-! ## 1. Unconditional Closing Arithmetic Contradiction -/

/-- Unconditional closing cut contradiction: for `h ≤ 4` exceptional points and cut size `E`,
the lower bound `3 * (26 - h) ≤ E` and upper budget `E ≤ 4 * h + 32` are incompatible. -/
theorem closing_cut_contradiction (h E : Nat)
    (hh : h ≤ 4) (hlo : 3 * (26 - h) ≤ E) (hhi : E ≤ 4 * h + 32) : False := by
  omega

/-- Quantitative version: for every `h ≤ 4`, the lower demand `3 * (26 - h)` exceeds
the exceptional supply `4 * h + 32` by at least 18. -/
theorem closing_cut_margin (h : Nat) (hh : h ≤ 4) :
    4 * h + 32 + 18 ≤ 3 * (26 - h) := by
  omega

/-- Profile-by-profile arithmetic contradictions for `h ∈ {1, 2, 3, 4}` (Profiles P1–P5). -/
theorem profile_P1_contradiction (E : Nat) (hlo : 66 ≤ E) (hhi : E ≤ 48) : False := by omega
theorem profile_P2_contradiction (E : Nat) (hlo : 69 ≤ E) (hhi : E ≤ 44) : False := by omega
theorem profile_P3_P4_contradiction (E : Nat) (hlo : 96 ≤ E) (hhi : E ≤ 40) : False := by omega
theorem profile_P5_contradiction (E : Nat) (hlo : 100 ≤ E) (hhi : E ≤ 36) : False := by omega

/-! ## 2. Local Cap from `AUDIT_README.md` Inequalities (Summed Form) -/

/-- First half of the `AUDIT_README.md` local-cap argument:
Without even invoking the extra contribution from a regular singleton `w`, having `s ≥ 2`
forces exact equality: `s = 2`, `h = 4`, `w_exc = 0` (`w` regular), and `sum_k = 2`
(`k = 1` at both regular extra positions). -/
theorem local_cap_audit_equality_forced
    (h w_exc s sum_x sum_n sum_k : Nat)
    (hh : h ≤ 4)
    (hk : s ≤ sum_k)
    (hx : sum_x + w_exc ≤ h)
    (hn : sum_n ≤ s)
    (hbase : 2 * s + sum_k ≤ sum_x + sum_n)
    (hs2 : 2 ≤ s) :
    s = 2 ∧ h = 4 ∧ w_exc = 0 ∧ sum_k = 2 := by
  omega

/-- Complete `AUDIT_README.md` local cap (summed form):
Adding the positive contribution from a regular singleton `w` when `k = 1` at all
regular extra positions (`hw_bonus`) contradicts equality and forces `s ≤ 1`. -/
theorem local_cap_audit_summed
    (h w_exc s sum_x sum_n sum_k : Nat)
    (hh : h ≤ 4)
    (hk : s ≤ sum_k)
    (hx : sum_x + w_exc ≤ h)
    (hn : sum_n ≤ s)
    (hbase : 2 * s + sum_k ≤ sum_x + sum_n)
    (hw_bonus : w_exc = 0 → sum_k = s → 1 ≤ s → 3 * s + 1 ≤ sum_x + sum_n) :
    s ≤ 1 := by
  by_cases hs2 : 2 ≤ s
  · have hEq := local_cap_audit_equality_forced h w_exc s sum_x sum_n sum_k hh hk hx hn hbase hs2
    rcases hEq with ⟨hs, hh4, hw0, hsk⟩
    have hbon := hw_bonus hw0 (by omega) (by omega)
    omega
  · omega

/-! ## 3. Local Cap in Per-Position `Fin 4` Dirty-Block Form -/

def r0 : Fin 4 := ⟨0, by decide⟩
def r1 : Fin 4 := ⟨1, by decide⟩
def r2 : Fin 4 := ⟨2, by decide⟩
def r3 : Fin 4 := ⟨3, by decide⟩

/-- Sum of a `Nat`-valued function over the 4 dirty-block positions `Fin 4`. -/
def sum4 (f : Fin 4 → Nat) : Nat :=
  f r0 + f r1 + f r2 + f r3

/-- Indicator sum counting how many of the 4 dirty-block positions satisfy `p`. -/
def count4 (p : Fin 4 → Bool) : Nat :=
  sum4 (fun r => if p r then 1 else 0)

/-- Per-position `Fin 4` local cap: if each regular extra position `r : Fin 4` satisfies
`x_r r + n_r r ≥ 2 + k_r r` with `k_r r ≥ 1`, and satisfies `x_r r + n_r r ≥ 4` when
`w` is regular and `k_r r = 1`, then the number of regular extra positions satisfies `s ≤ 1`. -/
theorem local_cap_audit_per_position
    (h : Nat) (w_reg : Bool)
    (isRegExtra : Fin 4 → Bool)
    (x_r n_r k_r : Fin 4 → Nat)
    (hh : h ≤ 4)
    (hk_pos : ∀ r : Fin 4, isRegExtra r = true → 1 ≤ k_r r)
    (hpos_base : ∀ r : Fin 4, isRegExtra r = true → 2 + k_r r ≤ x_r r + n_r r)
    (hpos_w : ∀ r : Fin 4, isRegExtra r = true → w_reg = true → k_r r = 1 → 4 ≤ x_r r + n_r r)
    (hsum_x : sum4 x_r + (if w_reg then 0 else 1) ≤ h)
    (hsum_n : sum4 n_r ≤ count4 isRegExtra) :
    count4 isRegExtra ≤ 1 := by
  have hk0 := hk_pos r0
  have hk1 := hk_pos r1
  have hk2 := hk_pos r2
  have hk3 := hk_pos r3
  have hb0 := hpos_base r0
  have hb1 := hpos_base r1
  have hb2 := hpos_base r2
  have hb3 := hpos_base r3
  have hw0 := hpos_w r0
  have hw1 := hpos_w r1
  have hw2 := hpos_w r2
  have hw3 := hpos_w r3
  unfold count4 sum4 at *
  cases w_reg <;>
    cases h0 : isRegExtra r0 <;>
    cases h1 : isRegExtra r1 <;>
    cases h2 : isRegExtra r2 <;>
    cases h3 : isRegExtra r3 <;>
    simp [h0, h1, h2, h3] at * <;>
    omega

/-- Sharper per-position cap for Profiles P3, P4, P5 (`h ≤ 2`):
under the same hypotheses, no regular extra position can exist (`s = 0`). -/
theorem local_cap_audit_per_position_le2
    (h : Nat) (w_reg : Bool)
    (isRegExtra : Fin 4 → Bool)
    (x_r n_r k_r : Fin 4 → Nat)
    (hh : h ≤ 2)
    (hk_pos : ∀ r : Fin 4, isRegExtra r = true → 1 ≤ k_r r)
    (hpos_base : ∀ r : Fin 4, isRegExtra r = true → 2 + k_r r ≤ x_r r + n_r r)
    (hpos_w : ∀ r : Fin 4, isRegExtra r = true → w_reg = true → k_r r = 1 → 4 ≤ x_r r + n_r r)
    (hsum_x : sum4 x_r + (if w_reg then 0 else 1) ≤ h)
    (hsum_n : sum4 n_r ≤ count4 isRegExtra) :
    count4 isRegExtra = 0 := by
  have hk0 := hk_pos r0
  have hk1 := hk_pos r1
  have hk2 := hk_pos r2
  have hk3 := hk_pos r3
  have hb0 := hpos_base r0
  have hb1 := hpos_base r1
  have hb2 := hpos_base r2
  have hb3 := hpos_base r3
  have hw0 := hpos_w r0
  have hw1 := hpos_w r1
  have hw2 := hpos_w r2
  have hw3 := hpos_w r3
  unfold count4 sum4 at *
  cases w_reg <;>
    cases h0 : isRegExtra r0 <;>
    cases h1 : isRegExtra r1 <;>
    cases h2 : isRegExtra r2 <;>
    cases h3 : isRegExtra r3 <;>
    simp [h0, h1, h2, h3] at * <;>
    omega

/-! ## 4. Explicitly Labeled Conditional Closing Theorem -/

/-- Sum of a `Nat`-valued function over all points of `Fin 26`. -/
def sumList (L : List Point) (f : Point → Nat) : Nat :=
  match L with
  | [] => 0
  | x :: xs => f x + sumList xs f

def sum26 (f : Point → Nat) : Nat :=
  sumList (List.finRange 26) f

theorem sumList_const_le (L : List Point) (isReg : Point → Bool) (f : Point → Nat) (c : Nat)
    (hge : ∀ x : Point, isReg x = true → c ≤ f x) :
    c * (L.filter isReg).length ≤ sumList L (fun x => if isReg x then f x else 0) := by
  induction L with
  | nil => simp [sumList]
  | cons x xs ih =>
    cases hx : isReg x
    · simp only [List.filter_cons, hx, Bool.false_eq_true, ↓reduceIte, sumList, Nat.zero_add]
      exact ih
    · simp only [List.filter_cons, hx, ↓reduceIte, List.length_cons, sumList, Nat.mul_add, Nat.mul_one]
      have hfx : c ≤ f x := hge x hx
      omega

/-- **CONDITIONAL THEOREM (Pilot 1 Closing Interface):**
Assuming that in a hypothetical 38-block `(26, 9, 3)`-covering:
- the regular set `isReg` has cardinality `26 - h` with `h ≤ 4`,
- every regular point `x` has `e_in x + e_out x = 4` and satisfies the local cap `e_in x ≤ 1`,
- the cut size `E = ∑_{x regular} e_out x` satisfies the exceptional budget `E ≤ 4 * h + 32`,
then a contradiction (`False`) follows unconditionally.

Note: Discharging these hypotheses from `Covering26_9_3 38` (via counting identities,
Theorem 2 link classification, `PG(2,3)` rigidity, and the Dirty-Block Star Lemma) is the
objective of later milestones. -/
theorem conditional_closing_contradiction
    (h : Nat) (isReg : Point → Bool) (e_in e_out : Point → Nat)
    (hh : h ≤ 4)
    (hcard : blockCard isReg = 26 - h)
    (htot : ∀ x : Point, isReg x = true → e_in x + e_out x = 4)
    (hcap : ∀ x : Point, isReg x = true → e_in x ≤ 1)
    (hbudget : sum26 (fun x => if isReg x then e_out x else 0) ≤ 4 * h + 32) :
    False := by
  have hge3 : ∀ x : Point, isReg x = true → 3 ≤ e_out x := by
    intro x hx
    have ht := htot x hx
    have hc := hcap x hx
    omega
  have hlo : 3 * (26 - h) ≤ sum26 (fun x => if isReg x then e_out x else 0) := by
    rw [← hcard]
    exact sumList_const_le (List.finRange 26) isReg e_out 3 hge3
  exact closing_cut_contradiction h (sum26 (fun x => if isReg x then e_out x else 0)) hh hlo hbudget

end C26
