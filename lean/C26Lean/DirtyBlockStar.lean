import C26Lean.Defs
import C26Lean.FinSum
import C26Lean.UpperBound
import C26Lean.ClosingArithmetic
import C26Lean.Counting
import C26Lean.Link13
import C26Lean.PG23Rigidity

/-!
# Dirty-Block Star Lemma and Conditional Proof of `C(26, 9, 3) = 39`

Formalizes Lemma 3 (the Dirty-Block Star Lemma) and connects it directly to Pilot 1's
`local_cap_audit_per_position`, `conditional_closing_contradiction`, `exists_covering_39`,
and `no_covering_le_38_of_no_38`, yielding the single conditional theorem:

```lean
theorem conditional_C26_9_3_eq_39 (hClass : Link13Classification) :
    Nonempty (Covering26_9_3 39) ∧ ∀ b : Nat, b ≤ 38 → ¬ Nonempty (Covering26_9_3 b)
```

with **only** the precisely stated `Link13Classification` (`∀ L : Link13, IsPG23Based L`)
remaining as an external mathematical hypothesis.
-/

namespace C26

/-! ## 1. Helper: Exact Two-Point Indicator Count on `Fin 13` -/

theorem countFin_eq_two_of_iff {n : Nat} (p : Fin n → Bool) (a b : Fin n) (hab : a ≠ b)
    (hiff : ∀ x : Fin n, p x = true ↔ x = a ∨ x = b) :
    countFin n p = 2 := by
  have heq : countFin n p =
      sumFin n (fun x => (if decide (x = a) then 1 else 0) + (if decide (x = b) then 1 else 0)) := by
    apply sumFin_congr
    intro x
    by_cases hxa : x = a
    · subst hxa
      have hp : p x = true := (hiff x).mpr (Or.inl rfl)
      simp [hp, hab]
    · by_cases hxb : x = b
      · subst hxb
        have hp : p x = true := (hiff x).mpr (Or.inr rfl)
        simp [hp, hxa]
      · have hp : p x = false := by
          cases hpx : p x
          · rfl
          · exfalso
            rcases (hiff x).mp hpx with h | h
            · exact hxa h
            · exact hxb h
        simp [hp, hxa, hxb]
  rw [heq, sumFin_add]
  have ca : sumFin n (fun x => if decide (x = a) = true then 1 else 0) = 1 := countFin_eq_one_single a
  have cb : sumFin n (fun x => if decide (x = b) = true then 1 else 0) = 1 := countFin_eq_one_single b
  omega

/-! ## 2. Triple-Multiplicity Obstruction from `PG(2,3)`-Based Links -/

/-- In a 38-block covering whose links are `PG(2,3)`-based, if `u` is regular and
`a, b ≠ u` both satisfy `pairExc C u a = 0` and `pairExc C u b = 0`, then
`tripleMult C u a b` is either 1 or 4 (in particular, never 2). -/
theorem tripleMult_one_or_four_of_pairExc_zero
    (C : Covering26_9_3 38) (hClass : Link13Classification)
    (u a b : Point) (hu : isReg C u = true)
    (hau : a ≠ u) (hbu : b ≠ u)
    (hea : pairExc C u a = 0) (heb : pairExc C u b = 0) :
    tripleMult C u a b = 1 ∨ tripleMult C u a b = 4 := by
  have hdeg : deg C u = 13 := (isReg_iff C u).mp hu
  rcases hClass (mkLink13 C u hdeg) with ⟨E⟩
  have hda : countFin 13 (fun blk => (mkLink13 C u hdeg).mem (idxOfOther u a hau) blk) = 4 := by
    rw [mkLink13_deg_eq_pairMult C u hdeg a hau, pairMult_eq_four_add_pairExc C u a (Ne.symm hau), hea]
  have hdb : countFin 13 (fun blk => (mkLink13 C u hdeg).mem (idxOfOther u b hbu) blk) = 4 := by
    rw [mkLink13_deg_eq_pairMult C u hdeg b hbu, pairMult_eq_four_add_pairExc C u b (Ne.symm hbu), heb]
  have hinter := inter_eq_one_or_four_of_deg4 E (idxOfOther u a hau) (idxOfOther u b hbu) hda hdb
  rw [mkLink13_inter_eq_tripleMult C u hdeg a b hau hbu] at hinter
  exact hinter

/-! ## 3. Dirty-Block Star Lemma & Local Cap `eIn C x ≤ 1` -/

/-- Helper: unique intersection of two distinct lines in `PG(2,3)`. -/
theorem pg23_exists_unique_inter (l₁ l₂ : Fin 13) (hne : l₁ ≠ l₂) :
    ∃ q : Fin 13, pg23Mem l₁ q = true ∧ pg23Mem l₂ q = true ∧
      ∀ q' : Fin 13, pg23Mem l₁ q' = true → pg23Mem l₂ q' = true → q' = q := by
  have h1 := pg23_inter_eq_one l₁ l₂ hne
  rcases exists_of_countFin_pos (by omega : 0 < countFin 13 (fun q => pg23Mem l₁ q && pg23Mem l₂ q)) with ⟨q, hq⟩
  simp only [Bool.and_eq_true] at hq
  refine ⟨q, hq.1, hq.2, ?_⟩
  intro q' h1' h2'
  exact eq_of_countFin_eq_one h1 (by simp [h1', h2']) (by simp [hq.1, hq.2])

/-- Helper: `count4` equals `countFin 4`. -/
theorem count4_eq_countFin4 (p : Fin 4 → Bool) : count4 p = countFin 4 p :=
  sum4_eq_sumFin4 (fun r => if p r then 1 else 0)

/-- **Lemma 3 (Dirty-Block Star Lemma) + Local Cap (`eIn C x ≤ 1`):**
Assuming `Link13Classification`, every regular point `x` in `C : Covering26_9_3 38`
satisfies `eIn C x ≤ 1`. -/
theorem regular_eIn_le_one
    (C : Covering26_9_3 38) (hClass : Link13Classification)
    (x : Point) (hx : isReg C x = true) :
    eIn C x ≤ 1 := by
  have hdegx : deg C x = 13 := (isReg_iff C x).mp hx
  let L := mkLink13 C x hdegx
  rcases hClass L with ⟨E⟩
  rcases pg23_rigidity E with ⟨L0, R⟩

  -- Extract unique singleton `wIdx : LinkPoint` with `E.baseLine wIdx = L0`
  have hw_ex : ∃ wIdx : LinkPoint, E.baseLine wIdx = L0 := by
    have hpos : 0 < lineMult E L0 := by rw [R.lineMult_L0]; omega
    rcases exists_of_countFin_pos hpos with ⟨wIdx, hw⟩
    exact ⟨wIdx, of_decide_eq_true hw⟩
  rcases hw_ex with ⟨wIdx, hwLine⟩
  have hw_uniq : ∀ y : LinkPoint, E.baseLine y = L0 → y = wIdx := fun y hy =>
    eq_of_countFin_eq_one R.lineMult_L0 (decide_eq_true hy) (decide_eq_true hwLine)
  have hw_deg4 : countFin 13 (fun b => L.mem wIdx b) = 4 := singleton_deg4 R wIdx hwLine
  have hw_exc0 : pairExc C x (otherPoint x wIdx) = 0 := by
    have hpm : pairMult C x (otherPoint x wIdx) = 4 := by
      have h1 := mkLink13_deg_eq_pairMult C x hdegx (otherPoint x wIdx) (otherPoint_ne x wIdx)
      rw [idxOfOther_otherPoint x wIdx] at h1
      exact h1.symm.trans hw_deg4
    have h2 := pairMult_eq_four_add_pairExc C x (otherPoint x wIdx) (Ne.symm (otherPoint_ne x wIdx))
    omega

  -- Extract unique extra point `pIdx r : LinkPoint` at each dirty block `r : Fin 4`
  have hp_ex : ∀ r : Fin 4, ∃ y : LinkPoint,
      L.mem y (E.fromPG (pg23LinePt L0 r)) = true ∧
      pg23Mem (E.baseLine y) (pg23LinePt L0 r) = false := by
    intro r
    have h1 := R.extraOn_on (pg23LinePt L0 r) (pg23LinePt_mem L0 r)
    rcases exists_of_countFin_pos (by omega : 0 < extraOn E (pg23LinePt L0 r)) with ⟨y, hy⟩
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hy
    exact ⟨y, hy.1, hy.2⟩
  let pIdx : Fin 4 → LinkPoint := fun r => Classical.choose (hp_ex r)
  have hp_mem : ∀ r : Fin 4, L.mem (pIdx r) (E.fromPG (pg23LinePt L0 r)) = true :=
    fun r => (Classical.choose_spec (hp_ex r)).1
  have hp_not_base : ∀ r : Fin 4, pg23Mem (E.baseLine (pIdx r)) (pg23LinePt L0 r) = false :=
    fun r => (Classical.choose_spec (hp_ex r)).2
  have hp_uniq : ∀ r : Fin 4, ∀ y : LinkPoint,
      L.mem y (E.fromPG (pg23LinePt L0 r)) = true →
      pg23Mem (E.baseLine y) (pg23LinePt L0 r) = false →
      y = pIdx r := by
    intro r y hm hnb
    have h1 := R.extraOn_on (pg23LinePt L0 r) (pg23LinePt_mem L0 r)
    exact eq_of_countFin_eq_one h1
      (by simp [hm, hnb])
      (by simp [hp_mem r, hp_not_base r])

  -- Exact formula: `pairExc C x (otherPoint x y) = count4 (fun r => decide (pIdx r = y))`
  have hpairExc_eq : ∀ y : LinkPoint,
      pairExc C x (otherPoint x y) = count4 (fun r => decide (pIdx r = y)) := by
    intro y
    have hdeg := point_deg_eq_four_add_dirtyExtra R y
    have hpm : countFin 13 (fun b => L.mem y b) = pairMult C x (otherPoint x y) := by
      have h1 := mkLink13_deg_eq_pairMult C x hdegx (otherPoint x y) (otherPoint_ne x y)
      rw [idxOfOther_otherPoint x y] at h1
      exact h1
    have hpe := pairMult_eq_four_add_pairExc C x (otherPoint x y) (Ne.symm (otherPoint_ne x y))
    have hc4 :
        count4 (fun r => L.mem y (E.fromPG (pg23LinePt L0 r)) &&
                         !(pg23Mem (E.baseLine y) (pg23LinePt L0 r))) =
        count4 (fun r => decide (pIdx r = y)) := by
      rw [count4_eq_countFin4, count4_eq_countFin4]
      apply countFin_congr
      intro r
      by_cases hyr : pIdx r = y
      · subst hyr
        simp [hp_mem r, hp_not_base r]
      · simp only [hyr, decide_false]
        cases hm : L.mem y (E.fromPG (pg23LinePt L0 r))
        · simp
        · cases hbl : pg23Mem (E.baseLine y) (pg23LinePt L0 r)
          · exfalso
            exact hyr (hp_uniq r y hm hbl).symm
          · simp
    omega

  -- `inA r y`: `y` is non-singleton and its base line passes through `pg23LinePt L0 r`
  let inA : Fin 4 → LinkPoint → Bool := fun r y =>
    decide (E.baseLine y ≠ L0) && pg23Mem (E.baseLine y) (pg23LinePt L0 r)

  -- **DIRTY-BLOCK STAR PART 1:**
  -- For `r : Fin 4`, any regular `u ∈ A_r` with `pairExc C x u = 0` satisfies `1 ≤ pairExc C u p_r` (and `u ≠ p_r`).
  have hstar_u : ∀ (r : Fin 4) (uIdx : LinkPoint),
      inA r uIdx = true →
      isReg C (otherPoint x uIdx) = true →
      pairExc C x (otherPoint x uIdx) = 0 →
      otherPoint x uIdx ≠ otherPoint x (pIdx r) ∧
      1 ≤ pairExc C (otherPoint x (pIdx r)) (otherPoint x uIdx) := by
    intro r uIdx huA huReg huExc0
    simp only [inA, Bool.and_eq_true, decide_eq_true_eq] at huA
    rcases huA with ⟨hu_ne_L0, hu_on_qr⟩
    have hu_ne_pLine : E.baseLine uIdx ≠ E.baseLine (pIdx r) := by
      intro heq
      rw [heq, hp_not_base r] at hu_on_qr
      cases hu_on_qr
    have hu_ne_pIdx : uIdx ≠ pIdx r := fun heq => hu_ne_pLine (congrArg E.baseLine heq)
    have hu_ne_p : otherPoint x uIdx ≠ otherPoint x (pIdx r) :=
      fun heq => hu_ne_pIdx (otherPoint_inj x heq)
    refine ⟨hu_ne_p, ?_⟩
    -- Compute `tripleMult C x u p = 2`
    have htm2 : tripleMult C x (otherPoint x uIdx) (otherPoint x (pIdx r)) = 2 := by
      have hint := mkLink13_inter_eq_tripleMult C x hdegx
        (otherPoint x uIdx) (otherPoint x (pIdx r))
        (otherPoint_ne x uIdx) (otherPoint_ne x (pIdx r))
      rw [idxOfOther_otherPoint x uIdx, idxOfOther_otherPoint x (pIdx r)] at hint
      rw [← hint]
      rw [← countFin_bijection E.fromPG E.toPG E.right_inv E.left_inv
        (fun b => L.mem uIdx b && L.mem (pIdx r) b)]
      -- Since `pairExc C x u = 0`, `uIdx` has degree 4 in `L`
      have hu_deg4 : countFin 13 (fun b => L.mem uIdx b) = 4 := by
        have h1 := mkLink13_deg_eq_pairMult C x hdegx (otherPoint x uIdx) (otherPoint_ne x uIdx)
        rw [idxOfOther_otherPoint x uIdx] at h1
        have h2 := pairMult_eq_four_add_pairExc C x (otherPoint x uIdx) (Ne.symm (otherPoint_ne x uIdx))
        change countFin 13 (fun b => (mkLink13 C x hdegx).mem uIdx b) = 4
        omega
      let q0 := pg23LinePt L0 r
      rcases pg23_exists_unique_inter (E.baseLine uIdx) (E.baseLine (pIdx r)) hu_ne_pLine with
        ⟨q1, hq1_u, hq1_p, hq1_uniq⟩
      have hq0_ne_q1 : q0 ≠ q1 := by
        intro heq
        rw [← heq, hp_not_base r] at hq1_p
        cases hq1_p
      apply countFin_eq_two_of_iff _ q0 q1 hq0_ne_q1
      intro q
      rw [mem_eq_baseLine_of_deg4 (E := E) uIdx hu_deg4 q]
      constructor
      · intro hboth
        simp only [Bool.and_eq_true] at hboth
        rcases hboth with ⟨hq_u, hq_pmem⟩
        cases hqL0 : pg23Mem L0 q
        · -- `q ∉ L0`: no extra incidences off `L0`, so `q ∈ baseLine (pIdx r)`, hence `q = q1`
          rw [no_extra_off_L0 R (pIdx r) q hqL0] at hq_pmem
          exact Or.inr (hq1_uniq q hq_u hq_pmem)
        · -- `q ∈ L0`: `baseLine uIdx ≠ L0` meets `L0` uniquely at `q0`
          have hint0 := pg23_inter_eq_one (E.baseLine uIdx) L0 hu_ne_L0
          exact Or.inl (eq_of_countFin_eq_one hint0
            (by simp [hq_u, hqL0])
            (by simp [q0, hu_on_qr, pg23LinePt_mem L0 r]))
      · rintro (hq | hq)
        · rw [hq]; simp [q0, hu_on_qr, hp_mem r]
        · rw [hq]; simp [hq1_u, E.contains_line (pIdx r) q1 hq1_p]
    -- Use `tripleMult_one_or_four_of_pairExc_zero` at regular point `u`
    rw [pairExc_symm]
    by_cases hzero : pairExc C (otherPoint x uIdx) (otherPoint x (pIdx r)) = 0
    · exfalso
      have h14 := tripleMult_one_or_four_of_pairExc_zero C hClass
        (otherPoint x uIdx) x (otherPoint x (pIdx r)) huReg
        (Ne.symm (otherPoint_ne x uIdx)) (Ne.symm hu_ne_p)
        (by rw [pairExc_symm]; exact huExc0) hzero
      rw [tripleMult_symm_12] at htm2
      omega
    · omega

  -- **DIRTY-BLOCK STAR PART 2 (`w`-bonus):**
  -- If `w` is regular and `pairExc C x p_r = 1`, then `1 ≤ pairExc C p_r w` (and `w ≠ p_r`).
  have hstar_w : ∀ r : Fin 4,
      isReg C (otherPoint x wIdx) = true →
      pairExc C x (otherPoint x (pIdx r)) = 1 →
      otherPoint x wIdx ≠ otherPoint x (pIdx r) ∧
      1 ≤ pairExc C (otherPoint x (pIdx r)) (otherPoint x wIdx) := by
    intro r hwReg hk1
    have hp_ne_L0 : E.baseLine (pIdx r) ≠ L0 := by
      intro heq
      have hm := pg23LinePt_mem L0 r
      have hnb := hp_not_base r
      rw [heq] at hnb
      rw [hnb] at hm
      cases hm
    have hw_ne_pIdx : wIdx ≠ pIdx r := fun heq => by
      have hbl : E.baseLine wIdx = E.baseLine (pIdx r) := congrArg E.baseLine heq
      rw [hwLine] at hbl
      exact hp_ne_L0 hbl.symm
    have hw_ne_p : otherPoint x wIdx ≠ otherPoint x (pIdx r) :=
      fun heq => hw_ne_pIdx (otherPoint_inj x heq)
    refine ⟨hw_ne_p, ?_⟩
    -- Compute `tripleMult C x w p = 2`
    have htm2 : tripleMult C x (otherPoint x wIdx) (otherPoint x (pIdx r)) = 2 := by
      have hint := mkLink13_inter_eq_tripleMult C x hdegx
        (otherPoint x wIdx) (otherPoint x (pIdx r))
        (otherPoint_ne x wIdx) (otherPoint_ne x (pIdx r))
      rw [idxOfOther_otherPoint x wIdx, idxOfOther_otherPoint x (pIdx r)] at hint
      rw [← hint]
      rw [← countFin_bijection E.fromPG E.toPG E.right_inv E.left_inv
        (fun b => L.mem wIdx b && L.mem (pIdx r) b)]
      let q0 := pg23LinePt L0 r
      rcases pg23_exists_unique_inter L0 (E.baseLine (pIdx r)) (Ne.symm hp_ne_L0) with
        ⟨q1, hq1_0, hq1_p, hq1_uniq⟩
      have hq0_ne_q1 : q0 ≠ q1 := by
        intro heq
        rw [← heq, hp_not_base r] at hq1_p
        cases hq1_p
      apply countFin_eq_two_of_iff _ q0 q1 hq0_ne_q1
      intro q
      rw [mem_eq_baseLine_of_deg4 (E := E) wIdx hw_deg4 q, hwLine]
      constructor
      · intro hboth
        simp only [Bool.and_eq_true] at hboth
        rcases hboth with ⟨hq0, hq_pmem⟩
        cases hq_pb : pg23Mem (E.baseLine (pIdx r)) q
        · -- `q ∈ L0` and `q ∉ baseLine (pIdx r)` → `pIdx r` is extra at `q = pg23LinePt L0 r'`
          rcases pg23LinePt_surj L0 q hq0 with ⟨r', hr'⟩
          rw [← hr'] at hq_pmem hq_pb
          have hp_eq : pIdx r = pIdx r' := hp_uniq r' (pIdx r) hq_pmem hq_pb
          -- If `r' ≠ r`, then `count4 (fun t => decide (pIdx t = pIdx r)) ≥ 2`, contradicting `hk1`!
          by_cases hrr : r' = r
          · subst hrr; exact Or.inl hr'.symm
          · exfalso
            have hc1 : countFin 4 (fun t => decide (pIdx t = pIdx r)) = 1 := by
              rw [← count4_eq_countFin4, ← hpairExc_eq (pIdx r)]
              exact hk1
            have heq := eq_of_countFin_eq_one hc1
              (decide_eq_true hp_eq.symm) (decide_eq_true rfl)
            exact hrr heq
        · exact Or.inr (hq1_uniq q hq0 hq_pb)
      · rintro (hq | hq)
        · rw [hq]; simp [q0, pg23LinePt_mem L0 r, hp_mem r]
        · rw [hq]; simp [hq1_0, E.contains_line (pIdx r) q1 hq1_p]
    rw [pairExc_symm]
    by_cases hzero : pairExc C (otherPoint x wIdx) (otherPoint x (pIdx r)) = 0
    · exfalso
      have h14 := tripleMult_one_or_four_of_pairExc_zero C hClass
        (otherPoint x wIdx) x (otherPoint x (pIdx r)) hwReg
        (Ne.symm (otherPoint_ne x wIdx)) (Ne.symm hw_ne_p)
        (by rw [pairExc_symm]; exact hw_exc0) hzero
      rw [tripleMult_symm_12] at htm2
      omega
    · omega

  -- Now instantiate Pilot 1's `local_cap_audit_per_position`!
  let isRegExtra : Fin 4 → Bool := fun r => isReg C (otherPoint x (pIdx r))
  let x_r : Fin 4 → Nat := fun r =>
    countFin 25 (fun y => inA r y && isExc C (otherPoint x y))
  let n_r : Fin 4 → Nat := fun r =>
    countFin 25 (fun y => inA r y && isReg C (otherPoint x y) &&
                          decide (1 ≤ pairExc C x (otherPoint x y)))
  let k_r : Fin 4 → Nat := fun r => pairExc C x (otherPoint x (pIdx r))

  -- (1) `k_r r ≥ 1`
  have hk_pos : ∀ r : Fin 4, isRegExtra r = true → 1 ≤ k_r r := by
    intro r _
    change 1 ≤ pairExc C x (otherPoint x (pIdx r))
    rw [hpairExc_eq (pIdx r), count4_eq_countFin4]
    unfold countFin
    have hle := single_le_sumFin r (fun t => if decide (pIdx t = pIdx r) = true then 1 else 0)
    simp only [decide_true, ↓reduceIte] at hle
    exact hle

  -- Helper: count of zero-excess regular points in `A_r` equals `6 - x_r r - n_r r`
  let z_r : Fin 4 → Nat := fun r =>
    countFin 25 (fun y => inA r y && isReg C (otherPoint x y) &&
                          decide (pairExc C x (otherPoint x y) = 0))
  have hpart_A : ∀ r : Fin 4, x_r r + n_r r + z_r r = 6 := by
    intro r
    have h6 : countFin 25 (inA r) = 6 := count_inA_eq_six R r
    have hsum : x_r r + n_r r + z_r r = countFin 25 (inA r) := by
      unfold x_r n_r z_r countFin
      rw [← sumFin_add, ← sumFin_add]
      apply sumFin_congr
      intro y
      cases hA : inA r y
      · simp [hA]
      · cases hreg : isReg C (otherPoint x y)
        · have hexc : isExc C (otherPoint x y) = true := by simp [isExc, hreg]
          simp [hA, hreg, hexc]
        · have hexc : isExc C (otherPoint x y) = false := by simp [isExc, hreg]
          by_cases hpe : pairExc C x (otherPoint x y) = 0
          · simp [hA, hreg, hexc, hpe]
          · have hge : 1 ≤ pairExc C x (otherPoint x y) := by omega
            simp [hA, hreg, hexc, hpe, hge]
    omega

  -- Helper: lower bound on `pointExc C p_r` from `{x}`, zero-excess regular `A_r`, and optionally `w`
  have hpos_base : ∀ r : Fin 4, isRegExtra r = true → 2 + k_r r ≤ x_r r + n_r r := by
    intro r hreg_p
    let p := otherPoint x (pIdx r)
    have hpe4 : pointExc C p = 4 := by
      rw [pointExc_eq, degExc_eq_zero_of_isReg C p hreg_p]
    have hsplit_x := sumFin_sub_point x (fun v => pairExc C p v)
    have hrest_ge : z_r r ≤ sumFin 26 (fun v => if decide (v ≠ x) then pairExc C p v else 0) := by
      rw [← sumFin_otherPoint x (fun v => pairExc C p v)]
      unfold z_r countFin
      apply sumFin_le_sumFin
      intro uIdx
      by_cases hcond : (inA r uIdx && isReg C (otherPoint x uIdx) &&
                        decide (pairExc C x (otherPoint x uIdx) = 0)) = true
      · simp only [hcond, ↓reduceIte]
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
        exact (hstar_u r uIdx hcond.1.1 hcond.1.2 hcond.2).2
      · have hf : (inA r uIdx && isReg C (otherPoint x uIdx) &&
                   decide (pairExc C x (otherPoint x uIdx) = 0)) = false :=
          Bool.eq_false_iff.mpr hcond
        simp [hf]
    have hpx : pairExc C p x = k_r r := pairExc_symm C p x
    have h6 := hpart_A r
    unfold pointExc at hpe4
    omega

  have hpos_w : ∀ r : Fin 4, isRegExtra r = true → isReg C (otherPoint x wIdx) = true →
      k_r r = 1 → 4 ≤ x_r r + n_r r := by
    intro r hreg_p hwReg hk1
    let p := otherPoint x (pIdx r)
    have hpe4 : pointExc C p = 4 := by
      rw [pointExc_eq, degExc_eq_zero_of_isReg C p hreg_p]
    have hsplit_x := sumFin_sub_point x (fun v => pairExc C p v)
    rw [← sumFin_otherPoint x (fun v => pairExc C p v)] at hsplit_x
    have hsplit_w := sumFin_sub_point wIdx (fun uIdx => pairExc C p (otherPoint x uIdx))
    have hrest_ge : z_r r ≤ sumFin 25 (fun uIdx =>
        if decide (uIdx ≠ wIdx) then pairExc C p (otherPoint x uIdx) else 0) := by
      unfold z_r countFin
      apply sumFin_le_sumFin
      intro uIdx
      by_cases hcond : (inA r uIdx && isReg C (otherPoint x uIdx) &&
                        decide (pairExc C x (otherPoint x uIdx) = 0)) = true
      · simp only [hcond, ↓reduceIte]
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
        have hu_ne_w : uIdx ≠ wIdx := by
          intro heq
          subst heq
          have hA := hcond.1.1
          simp only [inA, Bool.and_eq_true, decide_eq_true_eq] at hA
          exact hA.1 hwLine
        simp only [hu_ne_w, ne_eq, not_false_eq_true, decide_true, ↓reduceIte]
        exact (hstar_u r uIdx hcond.1.1 hcond.1.2 hcond.2).2
      · have hf : (inA r uIdx && isReg C (otherPoint x uIdx) &&
                   decide (pairExc C x (otherPoint x uIdx) = 0)) = false :=
          Bool.eq_false_iff.mpr hcond
        simp [hf]
    have hw_ge1 : 1 ≤ pairExc C p (otherPoint x wIdx) := (hstar_w r hwReg hk1).2
    have hpx : pairExc C p x = 1 := by rw [pairExc_symm]; exact hk1
    have h6 := hpart_A r
    unfold pointExc at hpe4
    omega

  -- Helper: for every `y : LinkPoint`, `sum4 (fun r => if inA r y then 1 else 0) = if y = wIdx then 0 else 1`
  have hinA_part : ∀ y : LinkPoint,
      sum4 (fun r => if inA r y then 1 else 0) = if decide (y = wIdx) then 0 else 1 := by
    intro y
    rw [sum4_eq_sumFin4]
    by_cases hyw : y = wIdx
    · subst hyw
      simp only [decide_true, ↓reduceIte]
      apply sumFin_eq_zero_iff.mpr
      intro r
      simp [inA, hwLine]
    · simp only [hyw, decide_false, Bool.false_eq_true, ↓reduceIte]
      have hneL0 : E.baseLine y ≠ L0 := fun heq => hyw (hw_uniq y heq)
      rcases pg23_exists_unique_inter (E.baseLine y) L0 hneL0 with ⟨q, hqy, hq0, hquniq⟩
      rcases pg23LinePt_surj L0 q hq0 with ⟨r0, hr0⟩
      rw [sumFin_eq_single r0]
      · simp [inA, hneL0, hr0, hqy]
      · intro r hne
        have hfls : pg23Mem (E.baseLine y) (pg23LinePt L0 r) = false := by
          cases hm : pg23Mem (E.baseLine y) (pg23LinePt L0 r)
          · rfl
          · exfalso
            have hqeq := hquniq (pg23LinePt L0 r) hm (pg23LinePt_mem L0 r)
            exact hne (pg23LinePt_inj L0 r r0 (hqeq.trans hr0.symm))
        simp [inA, hfls]

  -- (4) `sum4 x_r + (if isReg C w then 0 else 1) ≤ numExc C`
  have hsum_x : sum4 x_r + (if isReg C (otherPoint x wIdx) then 0 else 1) ≤ numExc C := by
    rw [sum4_eq_sumFin4]
    unfold x_r countFin
    rw [sumFin_comm]
    have hcol : sumFin 25 (fun y => sumFin 4 (fun r =>
        if inA r y && isExc C (otherPoint x y) then 1 else 0)) +
        (if isReg C (otherPoint x wIdx) then 0 else 1) =
        countFin 25 (fun y => isExc C (otherPoint x y)) := by
      have h1 : sumFin 25 (fun y => sumFin 4 (fun r =>
          if inA r y && isExc C (otherPoint x y) then 1 else 0)) =
          sumFin 25 (fun y => if decide (y ≠ wIdx) then
            (if isExc C (otherPoint x y) then 1 else 0) else 0) := by
        apply sumFin_congr
        intro y
        cases he : isExc C (otherPoint x y)
        · simp only [Bool.and_false, Bool.false_eq_true, ↓reduceIte]
          have hz : sumFin 4 (fun _ => (0 : Nat)) = 0 := sumFin_eq_zero_iff.mpr fun _ => rfl
          by_cases hyw : y = wIdx <;> simp [hyw, hz]
        · simp only [Bool.and_true, ↓reduceIte]
          have hp := hinA_part y
          rw [sum4_eq_sumFin4] at hp
          rw [hp]
          by_cases hyw : y = wIdx <;> simp [hyw]
      rw [h1]
      have hsp := sumFin_sub_point wIdx (fun y => if isExc C (otherPoint x y) then 1 else 0)
      unfold countFin
      rw [hsp]
      cases hr : isReg C (otherPoint x wIdx)
      · have he : isExc C (otherPoint x wIdx) = true := by simp [isExc, hr]
        simp [he]; omega
      · have he : isExc C (otherPoint x wIdx) = false := by simp [isExc, hr]
        simp [he]
    rw [hcol, countFin_otherPoint x (isExc C)]
    unfold numExc
    rw [blockCard_eq_countFin]
    exact countFin_le_countFin fun y hy => by
      simp only [Bool.and_eq_true] at hy
      exact hy.2

  -- Helper: `eIn C x = count4 isRegExtra`
  have heIn_eq : eIn C x = count4 isRegExtra := by
    unfold eIn
    have h1 : sumFin 26 (fun y => if isReg C y then pairExc C x y else 0) =
        sumFin 26 (fun y => if decide (y ≠ x) then
          (if isReg C y then pairExc C x y else 0) else 0) := by
      apply sumFin_congr
      intro y
      by_cases hyx : y = x
      · subst hyx; simp [pairExc_self]
      · simp [hyx]
    rw [h1, ← sumFin_otherPoint x (fun y => if isReg C y then pairExc C x y else 0)]
    have h2 : sumFin 25 (fun y => if isReg C (otherPoint x y) then pairExc C x (otherPoint x y) else 0) =
        sumFin 25 (fun y => sumFin 4 (fun r =>
          if isReg C (otherPoint x y) && decide (pIdx r = y) then 1 else 0)) := by
      apply sumFin_congr
      intro y
      cases hr : isReg C (otherPoint x y)
      · simp only [Bool.false_eq_true, ↓reduceIte, Bool.false_and]
        symm
        exact sumFin_eq_zero_iff.mpr fun _ => rfl
      · simp only [↓reduceIte, Bool.true_and, hpairExc_eq y, count4_eq_countFin4, countFin]
    rw [h2, sumFin_comm, count4_eq_countFin4]
    unfold countFin isRegExtra
    apply sumFin_congr
    intro r
    rw [sumFin_eq_single (pIdx r)]
    · simp
    · intro y hne
      simp [Ne.symm hne]

  -- (5) `sum4 n_r ≤ count4 isRegExtra`
  have hsum_n : sum4 n_r ≤ count4 isRegExtra := by
    rw [← heIn_eq, sum4_eq_sumFin4]
    unfold n_r countFin
    rw [sumFin_comm]
    -- Each `y : Fin 25` appears in at most one `inA r y`, and if `1 ≤ pairExc C x y`, contributes `1 ≤ pairExc C x y`
    have hle : sumFin 25 (fun y => sumFin 4 (fun r =>
        if inA r y && isReg C (otherPoint x y) && decide (1 ≤ pairExc C x (otherPoint x y)) then 1 else 0)) ≤
        sumFin 25 (fun y => if isReg C (otherPoint x y) then pairExc C x (otherPoint x y) else 0) := by
      apply sumFin_le_sumFin
      intro y
      cases hr : isReg C (otherPoint x y)
      · simp only [Bool.and_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
        rw [sumFin_eq_zero_iff.mpr fun _ => rfl]
        exact Nat.le_refl 0
      · simp only [Bool.and_true, ↓reduceIte]
        by_cases hge : 1 ≤ pairExc C x (otherPoint x y)
        · have hdec : decide (1 ≤ pairExc C x (otherPoint x y)) = true := decide_eq_true hge
          simp only [hdec, Bool.and_true]
          have hp := hinA_part y
          rw [sum4_eq_sumFin4] at hp
          rw [hp]
          by_cases hyw : y = wIdx <;> simp [hyw] <;> omega
        · have hdec : decide (1 ≤ pairExc C x (otherPoint x y)) = false := decide_eq_false hge
          simp only [hdec, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
          rw [sumFin_eq_zero_iff.mpr fun _ => rfl]
          exact Nat.zero_le _
    have hre : sumFin 25 (fun y => if isReg C (otherPoint x y) then pairExc C x (otherPoint x y) else 0) = eIn C x := by
      rw [sumFin_otherPoint x (fun y => if isReg C y then pairExc C x y else 0)]
      unfold eIn
      apply sumFin_congr
      intro y
      by_cases hyx : y = x
      · subst hyx; simp [pairExc_self]
      · simp [hyx]
    dsimp only at hle ⊢
    omega

  -- Apply Pilot 1's `local_cap_audit_per_position`!
  rw [heIn_eq]
  exact local_cap_audit_per_position (numExc C) (isReg C (otherPoint x wIdx))
    isRegExtra x_r n_r k_r (numExc_le_four C) hk_pos hpos_base hpos_w hsum_x hsum_n

/-! ## 4. Single Conditional Theorem: `C(26, 9, 3) = 39` -/

/-- **Conditional Impossibility of 38 Blocks:**
Assuming `Link13Classification` (every dual `(25, 8, 2)`-covering on 13 blocks is `PG(2,3)`-based),
no 38-block `(26, 9, 3)`-covering design exists. -/
theorem conditional_no_covering_38 (hClass : Link13Classification) :
    ¬ Nonempty (Covering26_9_3 38) := by
  rintro ⟨C⟩
  exact conditional_closing_contradiction
    (numExc C) (isReg C) (eIn C) (eOut C)
    (numExc_le_four C)
    (blockCard_isReg_eq C)
    (eIn_add_eOut_of_reg C)
    (regular_eIn_le_one C hClass)
    (cut_budget C)

/-- **Main Conditional Exactness Theorem (`C(26, 9, 3) = 39`):**
Conditional ONLY on `Link13Classification` (`∀ L : Link13, IsPG23Based L`):
1. A 39-block `(26, 9, 3)`-covering design exists (`Nonempty (Covering26_9_3 39)`).
2. No `(26, 9, 3)`-covering design with `b ≤ 38` blocks exists (`∀ b ≤ 38, ¬ Nonempty (Covering26_9_3 b)`). -/
theorem conditional_C26_9_3_eq_39 (hClass : Link13Classification) :
    Nonempty (Covering26_9_3 39) ∧ ∀ b : Nat, b ≤ 38 → ¬ Nonempty (Covering26_9_3 b) :=
  ⟨exists_covering_39, fun _ hb => no_covering_le_38_of_no_38 (conditional_no_covering_38 hClass) hb⟩

end C26
