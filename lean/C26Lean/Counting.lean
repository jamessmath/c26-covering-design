import C26Lean.Defs
import C26Lean.FinSum
import C26Lean.ClosingArithmetic

/-!
# Baseline Counting Identities for `Covering26_9_3 38`

Derives all necessary counting conditions directly from `C : Covering26_9_3 38`:
- `pairMult_ge_four`: every distinct pair `{x, y}` occurs in at least 4 blocks.
- `eight_mul_deg_eq`: `8 * deg C x = 100 + pointExc C x`.
- `deg_ge_thirteen`: every point occurs in at least 13 blocks.
- `pointExc_eq`: `pointExc C x = 4 + 8 * degExc C x`.
- `sum_deg_eq_342` and `sum_degExc_eq_four`: total degree 342, exactly 4 excess point incidences.
- `numExc_le_four`: at most 4 exceptional points (`deg C x > 13`).
- `cut_budget`: excess edges between regular (`deg = 13`) and exceptional points are at most `4 * h + 32`.
-/

namespace C26

/-- Bridge between Pilot 1's `sum26` and `sumFin 26`. -/
theorem sum26_eq_sumFin (f : Point → Nat) : sum26 f = sumFin 26 f := by
  unfold sum26 sumFin
  induction List.finRange 26 with
  | nil => rfl
  | cons a as ih => simp [sumList, sumL, ih]

variable {b : Nat}

/-- Degree of point `x` in a `b`-block covering: number of blocks containing `x`. -/
def deg (C : Covering26_9_3 b) (x : Point) : Nat :=
  countFin b (fun i => C.blocks i x)

/-- Pair multiplicity of `{x, y}`: number of blocks containing both `x` and `y`. -/
def pairMult (C : Covering26_9_3 b) (x y : Point) : Nat :=
  countFin b (fun i => C.blocks i x && C.blocks i y)

/-- Triple multiplicity of `{x, y, z}`: number of blocks containing `x`, `y`, and `z`. -/
def tripleMult (C : Covering26_9_3 b) (x y z : Point) : Nat :=
  countFin b (fun i => C.blocks i x && C.blocks i y && C.blocks i z)

theorem pairMult_symm (C : Covering26_9_3 b) (x y : Point) :
    pairMult C x y = pairMult C y x :=
  countFin_congr fun i => by cases C.blocks i x <;> cases C.blocks i y <;> rfl

theorem tripleMult_symm_12 (C : Covering26_9_3 b) (x y z : Point) :
    tripleMult C x y z = tripleMult C y x z :=
  countFin_congr fun i => by cases C.blocks i x <;> cases C.blocks i y <;> cases C.blocks i z <;> rfl

theorem tripleMult_symm_23 (C : Covering26_9_3 b) (x y z : Point) :
    tripleMult C x y z = tripleMult C x z y :=
  countFin_congr fun i => by cases C.blocks i x <;> cases C.blocks i y <;> cases C.blocks i z <;> rfl

/-- Counting points in block `i` other than `x` gives 8 when `x ∈ B_i`. -/
theorem block_other_points_one (C : Covering26_9_3 b) (i : Fin b) (x : Point)
    (hx : C.blocks i x = true) :
    countFin 26 (fun y => decide (y ≠ x) && C.blocks i y) = 8 := by
  have hcard : countFin 26 (C.blocks i) = 9 := by
    rw [← blockCard_eq_countFin]
    exact C.card_eq i
  have hsplit := sumFin_sub_point x (fun y => if C.blocks i y then 1 else 0)
  have h1 : countFin 26 (C.blocks i) =
      (if C.blocks i x then 1 else 0) +
      sumFin 26 (fun y => if decide (y ≠ x) then (if C.blocks i y then 1 else 0) else 0) := hsplit
  have h2 : sumFin 26 (fun y => if decide (y ≠ x) then (if C.blocks i y then 1 else 0) else 0) =
      countFin 26 (fun y => decide (y ≠ x) && C.blocks i y) :=
    sumFin_congr fun y => by by_cases hy : y = x <;> cases hb : C.blocks i y <;> simp [hy, hb]
  rw [h2, hx] at h1
  simp only [↓reduceIte] at h1
  omega

/-- Counting points in block `i` other than distinct `x, y` gives 7 when `x, y ∈ B_i`. -/
theorem block_other_points_two (C : Covering26_9_3 b) (i : Fin b) (x y : Point)
    (hxy : x ≠ y) (hx : C.blocks i x = true) (hy : C.blocks i y = true) :
    countFin 26 (fun z => decide (z ≠ x) && decide (z ≠ y) && C.blocks i z) = 7 := by
  have h8 := block_other_points_one C i x hx
  have hsplit := sumFin_sub_point y (fun z => if decide (z ≠ x) && C.blocks i z then 1 else 0)
  have h1 : countFin 26 (fun z => decide (z ≠ x) && C.blocks i z) =
      (if decide (y ≠ x) && C.blocks i y then 1 else 0) +
      sumFin 26 (fun z => if decide (z ≠ y) then (if decide (z ≠ x) && C.blocks i z then 1 else 0) else 0) :=
    hsplit
  have h2 : sumFin 26 (fun z => if decide (z ≠ y) then (if decide (z ≠ x) && C.blocks i z then 1 else 0) else 0) =
      countFin 26 (fun z => decide (z ≠ x) && decide (z ≠ y) && C.blocks i z) :=
    sumFin_congr fun z => by
      by_cases hzx : z = x <;> by_cases hzy : z = y <;> cases hb : C.blocks i z <;> simp [hzx, hzy, hb]
  have hyx : decide (y ≠ x) = true := decide_eq_true (Ne.symm hxy)
  rw [h2, h8, hyx, hy] at h1
  simp only [Bool.and_self, ↓reduceIte] at h1
  omega

/-- Number of points in `Fin 26` distinct from two distinct points `x ≠ y` is 24. -/
theorem count_ne_two (x y : Point) (hxy : x ≠ y) :
    countFin 26 (fun z => decide (z ≠ x) && decide (z ≠ y)) = 24 := by
  have h25 : countFin 26 (fun z => decide (z ≠ x)) = 25 := countFin_ne_eq x
  have hsplit := sumFin_sub_point y (fun z => if decide (z ≠ x) then 1 else 0)
  have h1 : countFin 26 (fun z => decide (z ≠ x)) =
      (if decide (y ≠ x) then 1 else 0) +
      sumFin 26 (fun z => if decide (z ≠ y) then (if decide (z ≠ x) then 1 else 0) else 0) :=
    hsplit
  have h2 : sumFin 26 (fun z => if decide (z ≠ y) then (if decide (z ≠ x) then 1 else 0) else 0) =
      countFin 26 (fun z => decide (z ≠ x) && decide (z ≠ y)) :=
    sumFin_congr fun z => by by_cases hzx : z = x <;> by_cases hzy : z = y <;> simp [hzx, hzy]
  have hyx : decide (y ≠ x) = true := decide_eq_true (Ne.symm hxy)
  rw [h2, h25, hyx] at h1
  simp only [↓reduceIte] at h1
  omega

/-- Every pair of distinct points `{x, y}` occurs in at least 4 blocks (since `7 * λ ≥ 24`). -/
theorem pairMult_ge_four (C : Covering26_9_3 b) (x y : Point) (hxy : x ≠ y) :
    4 ≤ pairMult C x y := by
  -- Double count `(i, z)` with `z ≠ x`, `z ≠ y`, `x, y, z ∈ B_i`
  have hLHS : 24 ≤ sumFin 26 (fun z => if decide (z ≠ x) && decide (z ≠ y) then tripleMult C x y z else 0) := by
    have h24 : 24 = countFin 26 (fun z => decide (z ≠ x) && decide (z ≠ y)) := (count_ne_two x y hxy).symm
    rw [h24]
    apply sumFin_le_sumFin
    intro z
    by_cases hzx : z = x
    · simp [hzx]
    · by_cases hzy : z = y
      · simp [hzy]
      · simp only [hzx, hzy, ne_eq, not_false_eq_true, decide_true, Bool.and_self, ↓reduceIte]
        rcases C.covers x y z hxy (Ne.symm hzx) (Ne.symm hzy) with ⟨i, hx, hy, hz⟩
        have hle := single_le_sumFin i (fun j => if C.blocks j x && C.blocks j y && C.blocks j z then 1 else 0)
        simp only [hx, hy, hz, Bool.and_self, ↓reduceIte] at hle
        exact hle
  have hswap :
      sumFin 26 (fun z => if decide (z ≠ x) && decide (z ≠ y) then tripleMult C x y z else 0) =
      sumFin b (fun i =>
        if C.blocks i x && C.blocks i y then
          countFin 26 (fun z => decide (z ≠ x) && decide (z ≠ y) && C.blocks i z)
        else 0) := by
    have h1 : sumFin 26 (fun z => if decide (z ≠ x) && decide (z ≠ y) then tripleMult C x y z else 0) =
        sumFin 26 (fun z => sumFin b (fun i =>
          if decide (z ≠ x) && decide (z ≠ y) && (C.blocks i x && C.blocks i y && C.blocks i z) then 1 else 0)) := by
      apply sumFin_congr
      intro z
      by_cases hcond : (decide (z ≠ x) && decide (z ≠ y)) = true
      · simp only [hcond, ↓reduceIte, Bool.true_and, tripleMult, countFin]
      · have hf : (decide (z ≠ x) && decide (z ≠ y)) = false := Bool.eq_false_iff.mpr hcond
        simp only [hf, Bool.false_eq_true, ↓reduceIte, Bool.false_and]
        symm
        exact sumFin_eq_zero_iff.mpr fun _ => rfl
    rw [h1, sumFin_comm]
    apply sumFin_congr
    intro i
    cases hx : C.blocks i x <;> cases hy : C.blocks i y
    · simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte]
      exact sumFin_eq_zero_iff.mpr fun _ => by simp
    · simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte]
      exact sumFin_eq_zero_iff.mpr fun _ => by simp
    · simp only [Bool.and_false, Bool.false_eq_true, ↓reduceIte]
      exact sumFin_eq_zero_iff.mpr fun _ => by simp
    · simp only [Bool.and_self, ↓reduceIte, Bool.true_and, countFin]
  have hRHS :
      sumFin b (fun i =>
        if C.blocks i x && C.blocks i y then
          countFin 26 (fun z => decide (z ≠ x) && decide (z ≠ y) && C.blocks i z)
        else 0) =
      7 * pairMult C x y := by
    have h1 :
        sumFin b (fun i =>
          if C.blocks i x && C.blocks i y then
            countFin 26 (fun z => decide (z ≠ x) && decide (z ≠ y) && C.blocks i z)
          else 0) =
        sumFin b (fun i => 7 * (if C.blocks i x && C.blocks i y then 1 else 0)) := by
      apply sumFin_congr
      intro i
      cases hx : C.blocks i x <;> cases hy : C.blocks i y
      · simp
      · simp
      · simp
      · simp only [Bool.and_self, ↓reduceIte, Nat.mul_one]
        exact block_other_points_two C i x y hxy hx hy
    rw [h1, sumFin_mul_left]
    rfl
  omega

/-- Sum of `pairMult C x y` over all `y ≠ x` equals `8 * deg C x`. -/
theorem sum_pairMult_eq_eight_deg (C : Covering26_9_3 b) (x : Point) :
    sumFin 26 (fun y => if decide (y ≠ x) then pairMult C x y else 0) = 8 * deg C x := by
  have h1 :
      sumFin 26 (fun y => if decide (y ≠ x) then pairMult C x y else 0) =
      sumFin 26 (fun y => sumFin b (fun i =>
        if decide (y ≠ x) && (C.blocks i x && C.blocks i y) then 1 else 0)) := by
    apply sumFin_congr
    intro y
    by_cases hyx : y = x
    · simp only [hyx, ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, ↓reduceIte, Bool.false_and]
      symm
      exact sumFin_eq_zero_iff.mpr fun _ => rfl
    · simp only [hyx, ne_eq, not_false_eq_true, decide_true, ↓reduceIte, Bool.true_and, pairMult, countFin]
  rw [h1, sumFin_comm]
  have h2 :
      sumFin b (fun i => sumFin 26 (fun y =>
        if decide (y ≠ x) && (C.blocks i x && C.blocks i y) then 1 else 0)) =
      sumFin b (fun i => 8 * (if C.blocks i x then 1 else 0)) := by
    apply sumFin_congr
    intro i
    cases hx : C.blocks i x
    · simp only [Bool.false_and, Bool.and_false, Bool.false_eq_true, ↓reduceIte, Nat.mul_zero]
      exact sumFin_eq_zero_iff.mpr fun _ => rfl
    · simp only [Bool.true_and, ↓reduceIte, Nat.mul_one]
      exact block_other_points_one C i x hx
  rw [h2, sumFin_mul_left]
  rfl

/-- Pair excess above the minimum 4 (defined to be 0 on the diagonal `x = y`). -/
def pairExc (C : Covering26_9_3 b) (x y : Point) : Nat :=
  if x = y then 0 else pairMult C x y - 4

theorem pairExc_self (C : Covering26_9_3 b) (x : Point) : pairExc C x x = 0 := by
  simp [pairExc]

theorem pairExc_symm (C : Covering26_9_3 b) (x y : Point) : pairExc C x y = pairExc C y x := by
  unfold pairExc
  by_cases hxy : x = y
  · subst hxy; simp
  · have hyx : y ≠ x := Ne.symm hxy
    simp [hxy, hyx, pairMult_symm]

theorem pairMult_eq_four_add_pairExc (C : Covering26_9_3 b) (x y : Point) (hxy : x ≠ y) :
    pairMult C x y = 4 + pairExc C x y := by
  unfold pairExc
  simp only [hxy, ↓reduceIte]
  have hge := pairMult_ge_four C x y hxy
  omega

/-- Point excess degree `e(x) = ∑_{y} e_{xy}` (summing over all `y`, since `e_{xx} = 0`). -/
def pointExc (C : Covering26_9_3 b) (x : Point) : Nat :=
  sumFin 26 (fun y => pairExc C x y)

/-- Fundamental incidence identity: `8 * deg C x = 100 + pointExc C x`. -/
theorem eight_mul_deg_eq (C : Covering26_9_3 b) (x : Point) :
    8 * deg C x = 100 + pointExc C x := by
  have h := sum_pairMult_eq_eight_deg C x
  have hdecomp :
      sumFin 26 (fun y => if decide (y ≠ x) then pairMult C x y else 0) =
      sumFin 26 (fun y => (if decide (y ≠ x) then 4 else 0) + pairExc C x y) := by
    apply sumFin_congr
    intro y
    by_cases hyx : y = x
    · subst hyx; simp [pairExc]
    · simp only [hyx, ne_eq, not_false_eq_true, decide_true, ↓reduceIte]
      exact pairMult_eq_four_add_pairExc C x y (Ne.symm hyx)
  rw [hdecomp, sumFin_add] at h
  have h100 : sumFin 26 (fun y => if decide (y ≠ x) then 4 else 0) = 100 := by
    have h4 : sumFin 26 (fun y => if decide (y ≠ x) then 4 else 0) =
        sumFin 26 (fun y => 4 * (if decide (y ≠ x) then 1 else 0)) :=
      sumFin_congr fun y => by by_cases hyx : y = x <;> simp [hyx]
    rw [h4, sumFin_mul_left]
    have h25 : sumFin 26 (fun y => if decide (y ≠ x) then 1 else 0) = 25 := countFin_ne_eq x
    omega
  rw [h100] at h
  exact h.symm

/-- Every point has degree at least 13. -/
theorem deg_ge_thirteen (C : Covering26_9_3 b) (x : Point) : 13 ≤ deg C x := by
  have h := eight_mul_deg_eq C x
  omega

/-- Excess point degree above 13. -/
def degExc (C : Covering26_9_3 b) (x : Point) : Nat :=
  deg C x - 13

theorem deg_eq_thirteen_add_degExc (C : Covering26_9_3 b) (x : Point) :
    deg C x = 13 + degExc C x := by
  unfold degExc
  have h := deg_ge_thirteen C x
  omega

/-- Exact point-excess formula: `pointExc C x = 4 + 8 * degExc C x`. -/
theorem pointExc_eq (C : Covering26_9_3 b) (x : Point) :
    pointExc C x = 4 + 8 * degExc C x := by
  have h1 := eight_mul_deg_eq C x
  have h2 := deg_eq_thirteen_add_degExc C x
  omega

/-- Total point incidences equal `9 * b`. -/
theorem sum_deg_eq_nine_b (C : Covering26_9_3 b) :
    sumFin 26 (deg C) = 9 * b := by
  unfold deg countFin
  rw [sumFin_comm]
  have h : sumFin b (fun i => sumFin 26 (fun x => if C.blocks i x then 1 else 0)) =
      sumFin b (fun _ => 9) := by
    apply sumFin_congr
    intro i
    have hcard := C.card_eq i
    rw [blockCard_eq_countFin] at hcard
    exact hcard
  rw [h, sumFin_const]
  omega

/-! ### Specialization to `b = 38`: Regular/Exceptional Partition and Cut Budget -/

/-- Total point incidences in a 38-block covering equal 342. -/
theorem sum_deg_eq_342 (C : Covering26_9_3 38) :
    sumFin 26 (deg C) = 342 := by
  have h := sum_deg_eq_nine_b C
  omega

/-- Exactly 4 excess point incidences exist in a 38-block covering: `∑_x (deg x - 13) = 4`. -/
theorem sum_degExc_eq_four (C : Covering26_9_3 38) :
    sumFin 26 (degExc C) = 4 := by
  have h342 := sum_deg_eq_342 C
  have hdecomp : sumFin 26 (deg C) = sumFin 26 (fun x => 13 + degExc C x) :=
    sumFin_congr fun x => deg_eq_thirteen_add_degExc C x
  rw [hdecomp, sumFin_add, sumFin_const] at h342
  omega

/-- Predicate for regular points (`deg C x = 13`). -/
def isReg (C : Covering26_9_3 38) (x : Point) : Bool :=
  deg C x == 13

/-- Predicate for exceptional points (`deg C x > 13`). -/
def isExc (C : Covering26_9_3 38) (x : Point) : Bool :=
  !(isReg C x)

/-- Number of exceptional points `h = |X|`. -/
def numExc (C : Covering26_9_3 38) : Nat :=
  blockCard (isExc C)

theorem isReg_iff (C : Covering26_9_3 38) (x : Point) :
    isReg C x = true ↔ deg C x = 13 := by
  simp [isReg]

theorem isExc_iff (C : Covering26_9_3 38) (x : Point) :
    isExc C x = true ↔ 1 ≤ degExc C x := by
  unfold isExc isReg degExc
  have hge := deg_ge_thirteen C x
  by_cases h13 : deg C x = 13
  · simp [h13]
  · have hne : (deg C x == 13) = false := beq_false_of_ne h13
    simp only [hne, Bool.not_false, true_iff]
    omega

theorem degExc_eq_zero_of_isReg (C : Covering26_9_3 38) (x : Point) (hx : isReg C x = true) :
    degExc C x = 0 := by
  have h13 := (isReg_iff C x).mp hx
  unfold degExc
  omega

/-- Number of exceptional points satisfies `h ≤ 4`. -/
theorem numExc_le_four (C : Covering26_9_3 38) : numExc C ≤ 4 := by
  unfold numExc
  rw [blockCard_eq_countFin]
  have hle : countFin 26 (isExc C) ≤ sumFin 26 (degExc C) := by
    apply sumFin_le_sumFin
    intro x
    cases hx : isExc C x
    · simp
    · simp only [↓reduceIte]
      exact (isExc_iff C x).mp hx
  rw [sum_degExc_eq_four C] at hle
  exact hle

/-- Regular set cardinality equals `26 - numExc C`. -/
theorem blockCard_isReg_eq (C : Covering26_9_3 38) :
    blockCard (isReg C) = 26 - numExc C := by
  have h := countFin_add_compl (isReg C)
  have h1 : blockCard (isReg C) = countFin 26 (isReg C) := blockCard_eq_countFin (isReg C)
  have h2 : numExc C = countFin 26 (fun x => !isReg C x) := by
    unfold numExc isExc
    exact blockCard_eq_countFin (fun x => !isReg C x)
  omega

/-- Internal excess degree of `x` (to regular points). -/
def eIn (C : Covering26_9_3 38) (x : Point) : Nat :=
  sumFin 26 (fun y => if isReg C y then pairExc C x y else 0)

/-- External/cut excess degree of `x` (to exceptional points). -/
def eOut (C : Covering26_9_3 38) (x : Point) : Nat :=
  sumFin 26 (fun y => if isExc C y then pairExc C x y else 0)

theorem eIn_add_eOut (C : Covering26_9_3 38) (x : Point) :
    eIn C x + eOut C x = pointExc C x := by
  unfold eIn eOut isExc pointExc
  exact (sumFin_split_bool (isReg C) (fun y => pairExc C x y)).symm

/-- Every regular point has `eIn C x + eOut C x = 4`. -/
theorem eIn_add_eOut_of_reg (C : Covering26_9_3 38) (x : Point) (hx : isReg C x = true) :
    eIn C x + eOut C x = 4 := by
  rw [eIn_add_eOut, pointExc_eq, degExc_eq_zero_of_isReg C x hx]

/-- Cut budget: total excess edges crossing from regular points to exceptional points
is at most `4 * numExc C + 32`. -/
theorem cut_budget (C : Covering26_9_3 38) :
    sum26 (fun x => if isReg C x then eOut C x else 0) ≤ 4 * numExc C + 32 := by
  rw [sum26_eq_sumFin]
  -- Swap double sum over regular x and exceptional z
  have h1 :
      sumFin 26 (fun x => if isReg C x then eOut C x else 0) =
      sumFin 26 (fun x => sumFin 26 (fun z =>
        if isReg C x && isExc C z then pairExc C x z else 0)) := by
    apply sumFin_congr
    intro x
    cases hx : isReg C x
    · simp only [Bool.false_eq_true, ↓reduceIte, Bool.false_and]
      symm
      exact sumFin_eq_zero_iff.mpr fun _ => rfl
    · simp only [↓reduceIte, Bool.true_and, eOut]
  rw [h1, sumFin_comm]
  -- Bound each exceptional z's cut contribution by `pointExc C z`
  have h2 :
      sumFin 26 (fun z => sumFin 26 (fun x =>
        if isReg C x && isExc C z then pairExc C x z else 0)) ≤
      sumFin 26 (fun z => if isExc C z then pointExc C z else 0) := by
    apply sumFin_le_sumFin
    intro z
    cases hz : isExc C z
    · simp only [Bool.and_false, Bool.false_eq_true, ↓reduceIte]
      rw [sumFin_eq_zero_iff.mpr fun _ => rfl]
      exact Nat.le_refl 0
    · simp only [Bool.and_true, ↓reduceIte, pointExc]
      apply sumFin_le_sumFin
      intro x
      cases isReg C x
      · simp
      · simp [pairExc_symm]
  -- Evaluate `∑_{z exc} pointExc C z = 4 * numExc C + 32`
  have h3 :
      sumFin 26 (fun z => if isExc C z then pointExc C z else 0) =
      4 * numExc C + 32 := by
    have hpt :
        sumFin 26 (fun z => if isExc C z then pointExc C z else 0) =
        sumFin 26 (fun z => (if isExc C z then 4 else 0) + 8 * degExc C z) := by
      apply sumFin_congr
      intro z
      cases hz : isExc C z
      · simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
        have hreg : isReg C z = true := by
          unfold isExc at hz
          cases hr : isReg C z <;> simp [hr] at hz ⊢
        rw [degExc_eq_zero_of_isReg C z hreg]
      · simp only [↓reduceIte, pointExc_eq]
    rw [hpt, sumFin_add, sumFin_mul_left, sum_degExc_eq_four C]
    have h4 : sumFin 26 (fun z => if isExc C z then 4 else 0) = 4 * numExc C := by
      unfold numExc
      rw [blockCard_eq_countFin]
      have hm : sumFin 26 (fun z => if isExc C z then 4 else 0) =
          sumFin 26 (fun z => 4 * (if isExc C z then 1 else 0)) :=
        sumFin_congr fun z => by cases isExc C z <;> simp
      rw [hm, sumFin_mul_left]
      rfl
    rw [h4]
  omega

end C26
