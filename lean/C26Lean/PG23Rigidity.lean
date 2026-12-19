import C26Lean.Defs
import C26Lean.FinSum
import C26Lean.ClosingArithmetic
import C26Lean.Link13

/-!
# Projective Plane `PG(2,3)` and Rigidity of `PG(2,3)`-Based Links (Lemma 2.5)

1. Defines the concrete projective plane `PG(2,3)` on `Fin 13` via the cyclic
   difference set `{0, 1, 3, 9} mod 13` and verifies its incidence axioms by pure
   kernel `decide`.
2. Defines the precise external link-classification hypothesis `Link13Classification`:
   every `Link13` is `PG(2,3)`-based (`IsPG23Based`).
3. Proves **Lemma 2.5 (`pg23_rigidity`)** unconditionally from `PG23Embedding L`:
   - `3 * lineMult E l₀ + lineExtra E l₀ = 7` for all 13 lines `l₀`,
   - unique singleton line `L₀` (`lineMult E L₀ = 1`, unique singleton `w`),
   - 12 doubled lines (`lineMult E l = 2` for all `l ≠ L₀`),
   - zero extra incidences off `L₀`, and exactly 1 extra point `extraPt r` on each
     of the 4 dirty points `pg23LinePt L₀ r` (`r : Fin 4`),
   - `inter_eq_one_or_four_of_deg4`: any two degree-4 link points intersect in 1 or 4 blocks,
   - `count_inA_eq_six`: each dirty position `r : Fin 4` has exactly 6 non-singleton points
     whose base line passes through `pg23LinePt L₀ r`.
-/

namespace C26

/-! ## 1. Concrete `PG(2,3)` on `Fin 13` -/

/-- Incidence predicate of `PG(2,3)`: line `l` contains point `p` iff
`(p - l) mod 13 ∈ {0, 1, 3, 9}`. -/
def pg23Mem (l p : Fin 13) : Bool :=
  let d := (p.val + 13 - l.val) % 13
  d == 0 || d == 1 || d == 3 || d == 9

/-- Explicit enumeration of the 4 points on line `l` of `PG(2,3)`. -/
def pg23LinePt (l : Fin 13) (r : Fin 4) : Fin 13 :=
  let off := match r.val with
    | 0 => 0
    | 1 => 1
    | 2 => 3
    | _ => 9
  ⟨(l.val + off) % 13, Nat.mod_lt _ (by decide)⟩

theorem pg23_line_card : ∀ l : Fin 13, countFin 13 (fun p => pg23Mem l p) = 4 := by decide

theorem pg23_point_deg : ∀ p : Fin 13, countFin 13 (fun l => pg23Mem l p) = 4 := by decide

theorem pg23_inter_eq_one :
    ∀ l₁ l₂ : Fin 13, l₁ ≠ l₂ → countFin 13 (fun p => pg23Mem l₁ p && pg23Mem l₂ p) = 1 := by
  decide

theorem pg23_exists_other_line (l₀ p : Fin 13) (hp : pg23Mem l₀ p = true) :
    ∃ l : Fin 13, l ≠ l₀ ∧ pg23Mem l p = true := by
  have h4 := pg23_point_deg p
  have hsplit := sumFin_sub_point l₀ (fun l => if pg23Mem l p then 1 else 0)
  have hpos : 0 < countFin 13 (fun l => decide (l ≠ l₀) && pg23Mem l p) := by
    have heq : sumFin 13 (fun l => if decide (l ≠ l₀) then (if pg23Mem l p then 1 else 0) else 0) =
        countFin 13 (fun l => decide (l ≠ l₀) && pg23Mem l p) :=
      sumFin_congr fun l => by by_cases hl : l = l₀ <;> cases hlp : pg23Mem l p <;> simp [hl, hlp]
    unfold countFin at h4
    rw [h4, heq, hp] at hsplit
    simp only [↓reduceIte] at hsplit
    omega
  rcases exists_of_countFin_pos hpos with ⟨l, hl⟩
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hl
  exact ⟨l, hl.1, hl.2⟩

theorem pg23LinePt_mem : ∀ l : Fin 13, ∀ r : Fin 4, pg23Mem l (pg23LinePt l r) = true := by
  decide

theorem pg23LinePt_inj :
    ∀ l : Fin 13, ∀ r₁ r₂ : Fin 4, pg23LinePt l r₁ = pg23LinePt l r₂ → r₁ = r₂ := by
  decide

/-- Explicit inverse of `pg23LinePt l` on points of line `l`. -/
def pg23LineIdx (l p : Fin 13) : Fin 4 :=
  match (p.val + 13 - l.val) % 13 with
  | 0 => ⟨0, by decide⟩
  | 1 => ⟨1, by decide⟩
  | 3 => ⟨2, by decide⟩
  | _ => ⟨3, by decide⟩

theorem pg23LinePt_pg23LineIdx :
    ∀ l p : Fin 13, pg23Mem l p = true → pg23LinePt l (pg23LineIdx l p) = p := by
  decide

theorem pg23LinePt_surj (l p : Fin 13) (hp : pg23Mem l p = true) :
    ∃ r : Fin 4, pg23LinePt l r = p :=
  ⟨pg23LineIdx l p, pg23LinePt_pg23LineIdx l p hp⟩

/-- `sum4` equals `sumFin 4`. -/
theorem sum4_eq_sumFin4 (f : Fin 4 → Nat) : sum4 f = sumFin 4 f := by
  have h : List.finRange 4 = [r0, r1, r2, r3] := by decide
  unfold sum4 sumFin
  rw [h]
  simp only [sumL]
  omega

/-- Summing `f` over the 4 points of line `l₀` equals `sum4 (fun r => f (pg23LinePt l₀ r))`. -/
theorem sumFin_pg23_line (l₀ : Fin 13) (f : Fin 13 → Nat) :
    sumFin 13 (fun p => if pg23Mem l₀ p then f p else 0) =
    sum4 (fun r => f (pg23LinePt l₀ r)) := by
  rw [sum4_eq_sumFin4]
  have h1 : sumFin 4 (fun r => f (pg23LinePt l₀ r)) =
      sumFin 4 (fun r => sumFin 13 (fun p => if decide (pg23LinePt l₀ r = p) then f p else 0)) :=
    sumFin_congr fun r => by
      symm
      rw [sumFin_eq_single (pg23LinePt l₀ r)]
      · simp
      · intro p hne; simp [Ne.symm hne]
  rw [h1, sumFin_comm]
  apply sumFin_congr
  intro p
  cases hmem : pg23Mem l₀ p
  · simp only [Bool.false_eq_true, ↓reduceIte]
    symm
    exact sumFin_eq_zero_iff.mpr fun r => by
      have hne : pg23LinePt l₀ r ≠ p := by
        intro heq
        have hm := pg23LinePt_mem l₀ r
        rw [heq, hmem] at hm
        cases hm
      simp [hne]
  · simp only [↓reduceIte]
    rcases pg23LinePt_surj l₀ p hmem with ⟨r₀, hr₀⟩
    symm
    rw [sumFin_eq_single r₀]
    · simp [hr₀]
    · intro r hne
      have hne' : pg23LinePt l₀ r ≠ p := by
        intro heq
        apply hne
        exact pg23LinePt_inj l₀ r r₀ (heq.trans hr₀.symm)
      simp [hne']

/-! ## 2. External Mathematical Hypothesis: `Link13Classification` (Theorem 2) -/

/-- An embedding witnessing that `L : Link13` is `PG(2,3)`-based:
a bijection `toPG / fromPG` between `L`'s 13 blocks and the 13 points of `PG(2,3)`,
and a base-line assignment `baseLine : LinkPoint → Fin 13` such that every subset
`S_y` in `L` contains the line `baseLine y`. -/
structure PG23Embedding (L : Link13) where
  toPG : LinkBlock → Fin 13
  fromPG : Fin 13 → LinkBlock
  left_inv : ∀ b : LinkBlock, fromPG (toPG b) = b
  right_inv : ∀ p : Fin 13, toPG (fromPG p) = p
  baseLine : LinkPoint → Fin 13
  contains_line : ∀ y : LinkPoint, ∀ p : Fin 13,
    pg23Mem (baseLine y) p = true → L.mem y (fromPG p) = true

/-- Predicate asserting that a `Link13` is `PG(2,3)`-based. -/
def IsPG23Based (L : Link13) : Prop :=
  Nonempty (PG23Embedding L)

/-- **External Mathematical Hypothesis (Theorem 2 — Link13 Classification):**
Every dual `(25, 8, 2)`-covering design on 13 blocks is `PG(2,3)`-based. -/
def Link13Classification : Prop :=
  ∀ L : Link13, IsPG23Based L

/-! ## 3. Proof of `PG(2,3)` Rigidity (Lemma 2.5) -/

section Rigidity

variable {L : Link13} (E : PG23Embedding L)

/-- Multiplicity `n(l)`: number of link points assigned to base line `l`. -/
def lineMult (l : Fin 13) : Nat :=
  countFin 25 (fun y => decide (E.baseLine y = l))

/-- Extra incidences on `PG(2,3)` point `p`: link points containing `fromPG p`
whose base line does not contain `p`. -/
def extraOn (p : Fin 13) : Nat :=
  countFin 25 (fun y => L.mem y (E.fromPG p) && !(pg23Mem (E.baseLine y) p))

/-- Total extra incidences summed over the 4 points of line `l₀`. -/
def lineExtra (l₀ : Fin 13) : Nat :=
  sumFin 13 (fun p => if pg23Mem l₀ p then extraOn E p else 0)

theorem sum_lineMult : sumFin 13 (lineMult E) = 25 := by
  unfold lineMult countFin
  rw [sumFin_comm]
  have h : sumFin 25 (fun y => sumFin 13 (fun l => if decide (E.baseLine y = l) then 1 else 0)) =
      sumFin 25 (fun _ => 1) := by
    apply sumFin_congr
    intro y
    rw [sumFin_eq_single (E.baseLine y)]
    · simp
    · intro l hne; simp [Ne.symm hne]
  rw [h, sumFin_const, Nat.mul_one]

/-- Every `PG(2,3)` point `p` has 8 total incidences: base-line incidences plus extra incidences. -/
theorem point_incidence (p : Fin 13) :
    sumFin 13 (fun l => if pg23Mem l p then lineMult E l else 0) + extraOn E p = 8 := by
  have hdeg : countFin 25 (fun y => L.mem y (E.fromPG p)) = 8 := L.block_deg8 (E.fromPG p)
  -- Express base-line incidences at `p` as a count over `y : Fin 25`
  have hbase : sumFin 13 (fun l => if pg23Mem l p then lineMult E l else 0) =
      countFin 25 (fun y => pg23Mem (E.baseLine y) p) := by
    have h1 : sumFin 13 (fun l => if pg23Mem l p then lineMult E l else 0) =
        sumFin 13 (fun l => sumFin 25 (fun y =>
          if pg23Mem l p && decide (E.baseLine y = l) then 1 else 0)) := by
      apply sumFin_congr
      intro l
      cases hlp : pg23Mem l p
      · simp only [Bool.false_eq_true, ↓reduceIte, Bool.false_and]
        symm
        exact sumFin_eq_zero_iff.mpr fun _ => rfl
      · simp only [↓reduceIte, Bool.true_and, lineMult, countFin]
    rw [h1, sumFin_comm]
    apply sumFin_congr
    intro y
    rw [sumFin_eq_single (E.baseLine y)]
    · simp
    · intro l hne
      simp [Ne.symm hne]
  rw [hbase]
  unfold extraOn countFin
  rw [← sumFin_add]
  have hcomb :
      sumFin 25 (fun y =>
        (if pg23Mem (E.baseLine y) p = true then 1 else 0) +
        (if (L.mem y (E.fromPG p) && !pg23Mem (E.baseLine y) p) = true then 1 else 0)) =
      countFin 25 (fun y => L.mem y (E.fromPG p)) := by
    apply sumFin_congr
    intro y
    cases hbl : pg23Mem (E.baseLine y) p
    · cases hm : L.mem y (E.fromPG p) <;> simp [hbl, hm]
    · have hm := E.contains_line y p hbl
      simp [hbl, hm]
  rw [hcomb, hdeg]

/-- Total extra incidences across all 13 blocks equal 4. -/
theorem sum_extraOn : sumFin 13 (extraOn E) = 4 := by
  have h8 : sumFin 13 (fun p =>
      sumFin 13 (fun l => if pg23Mem l p then lineMult E l else 0) + extraOn E p) =
      sumFin 13 (fun _ => 8) :=
    sumFin_congr fun p => point_incidence E p
  rw [sumFin_add, sumFin_const] at h8
  have hbase : sumFin 13 (fun p => sumFin 13 (fun l => if pg23Mem l p then lineMult E l else 0)) = 100 := by
    rw [sumFin_comm]
    have h4 : sumFin 13 (fun l => sumFin 13 (fun p => if pg23Mem l p then lineMult E l else 0)) =
        sumFin 13 (fun l => 4 * lineMult E l) := by
      apply sumFin_congr
      intro l
      have hmul : sumFin 13 (fun p => if pg23Mem l p then lineMult E l else 0) =
          sumFin 13 (fun p => lineMult E l * (if pg23Mem l p then 1 else 0)) :=
        sumFin_congr fun p => by cases pg23Mem l p <;> simp
      rw [hmul, sumFin_mul_left]
      have hc := pg23_line_card l
      unfold countFin at hc
      rw [hc]
      omega
    rw [h4, sumFin_mul_left, sum_lineMult E]
  omega

/-- Key integer inversion identity (eliminating rational matrix inversion):
for every line `l₀`, `3 * lineMult E l₀ + lineExtra E l₀ = 7`. -/
theorem three_mul_lineMult_add_lineExtra (l₀ : Fin 13) :
    3 * lineMult E l₀ + lineExtra E l₀ = 7 := by
  have hsum :
      sumFin 13 (fun p => if pg23Mem l₀ p then
        (sumFin 13 (fun l => if pg23Mem l p then lineMult E l else 0) + extraOn E p) else 0) =
      32 := by
    have h8 : sumFin 13 (fun p => if pg23Mem l₀ p then
        (sumFin 13 (fun l => if pg23Mem l p then lineMult E l else 0) + extraOn E p) else 0) =
        sumFin 13 (fun p => 8 * (if pg23Mem l₀ p then 1 else 0)) :=
      sumFin_congr fun p => by
        cases hlp : pg23Mem l₀ p
        · simp
        · simp [point_incidence E p]
    rw [h8, sumFin_mul_left]
    have hc := pg23_line_card l₀
    unfold countFin at hc
    rw [hc]
  -- Split LHS into base part + `lineExtra E l₀`
  have hsplit :
      sumFin 13 (fun p => if pg23Mem l₀ p then
        (sumFin 13 (fun l => if pg23Mem l p then lineMult E l else 0) + extraOn E p) else 0) =
      sumFin 13 (fun p => if pg23Mem l₀ p then
        sumFin 13 (fun l => if pg23Mem l p then lineMult E l else 0) else 0) +
      lineExtra E l₀ := by
    unfold lineExtra
    rw [← sumFin_add]
    exact sumFin_congr fun p => by cases pg23Mem l₀ p <;> simp
  rw [hsplit] at hsum
  -- Swap double sum in the base part: `l₀` appears 4 times, every `l ≠ l₀` appears 1 time!
  have hbase :
      sumFin 13 (fun p => if pg23Mem l₀ p then
        sumFin 13 (fun l => if pg23Mem l p then lineMult E l else 0) else 0) =
      3 * lineMult E l₀ + 25 := by
    have h1 :
        sumFin 13 (fun p => if pg23Mem l₀ p then
          sumFin 13 (fun l => if pg23Mem l p then lineMult E l else 0) else 0) =
        sumFin 13 (fun p => sumFin 13 (fun l =>
          if pg23Mem l₀ p && pg23Mem l p then lineMult E l else 0)) := by
      apply sumFin_congr
      intro p
      cases hp : pg23Mem l₀ p
      · simp only [Bool.false_eq_true, ↓reduceIte, Bool.false_and]
        symm
        exact sumFin_eq_zero_iff.mpr fun _ => rfl
      · simp only [↓reduceIte, Bool.true_and]
    rw [h1, sumFin_comm]
    have h2 :
        sumFin 13 (fun l => sumFin 13 (fun p =>
          if pg23Mem l₀ p && pg23Mem l p then lineMult E l else 0)) =
        sumFin 13 (fun l => (if decide (l = l₀) then 3 * lineMult E l else 0) + lineMult E l) := by
      apply sumFin_congr
      intro l
      have hmul : sumFin 13 (fun p => if pg23Mem l₀ p && pg23Mem l p then lineMult E l else 0) =
          sumFin 13 (fun p => lineMult E l * (if pg23Mem l₀ p && pg23Mem l p then 1 else 0)) :=
        sumFin_congr fun p => by cases pg23Mem l₀ p && pg23Mem l p <;> simp
      rw [hmul, sumFin_mul_left]
      by_cases hll : l = l₀
      · subst hll
        have hc : sumFin 13 (fun p => if pg23Mem l p && pg23Mem l p then 1 else 0) = 4 := by
          have := pg23_line_card l
          unfold countFin at this
          simpa [Bool.and_self] using this
        rw [hc]
        simp
        omega
      · have hc : sumFin 13 (fun p => if pg23Mem l₀ p && pg23Mem l p then 1 else 0) = 1 :=
          pg23_inter_eq_one l₀ l (Ne.symm hll)
        rw [hc]
        simp [hll]
    rw [h2, sumFin_add, sum_lineMult E]
    have hsingle : sumFin 13 (fun l => if decide (l = l₀) then 3 * lineMult E l else 0) =
        3 * lineMult E l₀ := by
      rw [sumFin_eq_single l₀]
      · simp
      · intro l hne; simp [hne]
    rw [hsingle]
  omega

theorem lineExtra_le_four (l₀ : Fin 13) : lineExtra E l₀ ≤ 4 := by
  unfold lineExtra
  have hle : sumFin 13 (fun p => if pg23Mem l₀ p then extraOn E p else 0) ≤ sumFin 13 (extraOn E) :=
    sumFin_le_sumFin fun p => by cases pg23Mem l₀ p <;> simp
  rw [sum_extraOn E] at hle
  exact hle

/-- Every line `l₀` satisfies either `(lineExtra = 1, lineMult = 2)` or `(lineExtra = 4, lineMult = 1)`. -/
theorem lineExtra_cases (l₀ : Fin 13) :
    (lineExtra E l₀ = 1 ∧ lineMult E l₀ = 2) ∨ (lineExtra E l₀ = 4 ∧ lineMult E l₀ = 1) := by
  have h1 := three_mul_lineMult_add_lineExtra E l₀
  have h2 := lineExtra_le_four E l₀
  omega

/-- Sum of `lineExtra` over all 13 lines equals `4 * 4 = 16`. -/
theorem sum_lineExtra : sumFin 13 (lineExtra E) = 16 := by
  unfold lineExtra
  rw [sumFin_comm]
  have h4 : sumFin 13 (fun p => sumFin 13 (fun l => if pg23Mem l p then extraOn E p else 0)) =
      sumFin 13 (fun p => 4 * extraOn E p) := by
    apply sumFin_congr
    intro p
    have hmul : sumFin 13 (fun l => if pg23Mem l p then extraOn E p else 0) =
        sumFin 13 (fun l => extraOn E p * (if pg23Mem l p then 1 else 0)) :=
      sumFin_congr fun l => by cases pg23Mem l p <;> simp
    rw [hmul, sumFin_mul_left]
    have hc := pg23_point_deg p
    unfold countFin at hc
    rw [hc]
    omega
  rw [h4, sumFin_mul_left, sum_extraOn E]

/-- Exactly one line of `PG(2,3)` has `lineMult = 1` (the unique singleton line `L₀`). -/
theorem count_singleton_lines :
    countFin 13 (fun l => decide (lineMult E l = 1)) = 1 := by
  have h16 := sum_lineExtra E
  have hdecomp : sumFin 13 (lineExtra E) =
      sumFin 13 (fun l => (1 : Nat) + 3 * (if decide (lineMult E l = 1) then 1 else 0)) := by
    apply sumFin_congr
    intro l
    rcases lineExtra_cases E l with ⟨he, hm⟩ | ⟨he, hm⟩
    · simp [he, hm]
    · simp [he, hm]
  have hadd := sumFin_add (n := 13) (fun _ => (1 : Nat))
    (fun l => 3 * (if decide (lineMult E l = 1) then 1 else 0))
  have h13 : sumFin 13 (fun _ => (1 : Nat)) = 13 := sumFin_const 13 1
  have hmul := sumFin_mul_left (n := 13) 3 (fun l => if decide (lineMult E l = 1) then 1 else 0)
  rw [hdecomp, hadd, h13, hmul] at h16
  unfold countFin
  change sumFin 13 (fun l => if decide (lineMult E l = 1) = true then 1 else 0) = 1
  omega

end Rigidity

/-- Packaged rigidity predicate (Lemma 2.5): `L₀` is the unique singleton line of `E`,
all 12 other lines have multiplicity 2, zero extra incidences occur off `L₀`, and
exactly one extra incidence occurs on each of the 4 dirty points of `L₀`. -/
structure IsRigidSingletonLine {L : Link13} (E : PG23Embedding L) (L0 : Fin 13) : Prop where
  lineMult_L0 : lineMult E L0 = 1
  lineMult_ne : ∀ l : Fin 13, l ≠ L0 → lineMult E l = 2
  extraOn_off : ∀ p : Fin 13, pg23Mem L0 p = false → extraOn E p = 0
  extraOn_on : ∀ p : Fin 13, pg23Mem L0 p = true → extraOn E p = 1

/-- **Lemma 2.5 (`PG(2,3)` Rigidity):** Every `PG(2,3)`-based `Link13` possesses a
unique rigid singleton line `L₀`. -/
theorem pg23_rigidity {L : Link13} (E : PG23Embedding L) :
    ∃ L0 : Fin 13, IsRigidSingletonLine E L0 := by
  have hc1 := count_singleton_lines E
  rcases exists_of_countFin_pos (by omega : 0 < countFin 13 (fun l => decide (lineMult E l = 1))) with ⟨L0, hL0⟩
  have hmL0 : lineMult E L0 = 1 := of_decide_eq_true hL0
  have hmNe : ∀ l : Fin 13, l ≠ L0 → lineMult E l = 2 := by
    intro l hne
    rcases lineExtra_cases E l with ⟨_, h2⟩ | ⟨_, h1⟩
    · exact h2
    · exfalso
      have heq := eq_of_countFin_eq_one hc1 (decide_eq_true h1) hL0
      exact hne heq
  have hexL0 : lineExtra E L0 = 4 := by
    have := three_mul_lineMult_add_lineExtra E L0
    omega
  have hexOff : ∀ p : Fin 13, pg23Mem L0 p = false → extraOn E p = 0 := by
    have hsplit := sumFin_split_bool (fun p : Fin 13 => pg23Mem L0 p) (extraOn E)
    have htot := sum_extraOn E
    have hrest : sumFin 13 (fun p => if !pg23Mem L0 p then extraOn E p else 0) = 0 := by
      unfold lineExtra at hexL0
      omega
    intro p hp
    have hz := sumFin_eq_zero_iff.mp hrest p
    simp [hp] at hz
    exact hz
  have hexOn : ∀ p : Fin 13, pg23Mem L0 p = true → extraOn E p = 1 := by
    intro p hp
    rcases pg23_exists_other_line L0 p hp with ⟨l, hne, hlp⟩
    have hl_ex : lineExtra E l = 1 := by
      have h1 := three_mul_lineMult_add_lineExtra E l
      have h2 := hmNe l hne
      omega
    -- On `l`, every `q ≠ p` with `q ∈ l` satisfies `q ∉ L0`, hence `extraOn E q = 0`!
    have hsingle : lineExtra E l = extraOn E p := by
      unfold lineExtra
      rw [sumFin_eq_single p]
      · simp [hlp]
      · intro q hqp
        cases hql : pg23Mem l q
        · simp
        · simp only [↓reduceIte]
          apply hexOff q
          cases hq0 : pg23Mem L0 q
          · rfl
          · exfalso
            have hint := pg23_inter_eq_one L0 l (Ne.symm hne)
            have heq := eq_of_countFin_eq_one hint
              (show (pg23Mem L0 q && pg23Mem l q) = true by simp [hq0, hql])
              (show (pg23Mem L0 p && pg23Mem l p) = true by simp [hp, hlp])
            exact hqp heq
    omega
  exact ⟨L0, ⟨hmL0, hmNe, hexOff, hexOn⟩⟩

/-! ## 4. Structural Consequences of `IsRigidSingletonLine` for Dirty-Block Analysis -/

section RigidCorollaries

variable {L : Link13} {E : PG23Embedding L} {L0 : Fin 13}

/-- Any link point `y` of degree 4 contains ONLY the 4 blocks of its base line. -/
theorem mem_eq_baseLine_of_deg4 (y : LinkPoint)
    (hdeg4 : countFin 13 (fun b => L.mem y b) = 4) (p : Fin 13) :
    L.mem y (E.fromPG p) = pg23Mem (E.baseLine y) p := by
  have hcnt : countFin 13 (fun p => L.mem y (E.fromPG p)) = 4 := by
    rw [countFin_bijection E.fromPG E.toPG E.right_inv E.left_inv (fun b => L.mem y b)]
    exact hdeg4
  have hbase : countFin 13 (fun p => pg23Mem (E.baseLine y) p) = 4 :=
    pg23_line_card (E.baseLine y)
  have hdiff : sumFin 13 (fun q =>
      if L.mem y (E.fromPG q) && !(pg23Mem (E.baseLine y) q) then 1 else 0) = 0 := by
    have hadd :
        sumFin 13 (fun q =>
          (if pg23Mem (E.baseLine y) q = true then 1 else 0) +
          (if (L.mem y (E.fromPG q) && !(pg23Mem (E.baseLine y) q)) = true then 1 else 0)) =
        countFin 13 (fun q => L.mem y (E.fromPG q)) := by
      apply sumFin_congr
      intro q
      cases hbl : pg23Mem (E.baseLine y) q
      · cases hm : L.mem y (E.fromPG q) <;> simp [hbl, hm]
      · have hm := E.contains_line y q hbl
        simp [hbl, hm]
    rw [sumFin_add] at hadd
    unfold countFin at hcnt hbase hadd
    dsimp only at hcnt hbase hadd
    omega
  cases hbl : pg23Mem (E.baseLine y) p
  · have hz := sumFin_eq_zero_iff.mp hdiff p
    cases hm : L.mem y (E.fromPG p)
    · rfl
    · simp [hbl, hm] at hz
  · exact E.contains_line y p hbl

/-- Two degree-4 link points in a `PG(2,3)`-based link meet in either 1 or 4 blocks (never 2!). -/
theorem inter_eq_one_or_four_of_deg4 (E : PG23Embedding L) (y z : LinkPoint)
    (hy : countFin 13 (fun b => L.mem y b) = 4)
    (hz : countFin 13 (fun b => L.mem z b) = 4) :
    countFin 13 (fun b => L.mem y b && L.mem z b) = 1 ∨
    countFin 13 (fun b => L.mem y b && L.mem z b) = 4 := by
  have hbij : countFin 13 (fun b => L.mem y b && L.mem z b) =
      countFin 13 (fun p => L.mem y (E.fromPG p) && L.mem z (E.fromPG p)) :=
    (countFin_bijection E.fromPG E.toPG E.right_inv E.left_inv
      (fun b => L.mem y b && L.mem z b)).symm
  rw [hbij]
  have heq : countFin 13 (fun p => L.mem y (E.fromPG p) && L.mem z (E.fromPG p)) =
      countFin 13 (fun p => pg23Mem (E.baseLine y) p && pg23Mem (E.baseLine z) p) :=
    countFin_congr fun p => by
      rw [mem_eq_baseLine_of_deg4 (E := E) y hy p, mem_eq_baseLine_of_deg4 (E := E) z hz p]
  rw [heq]
  by_cases hll : E.baseLine y = E.baseLine z
  · right
    rw [hll]
    have := pg23_line_card (E.baseLine z)
    simpa [Bool.and_self] using this
  · left
    exact pg23_inter_eq_one (E.baseLine y) (E.baseLine z) hll

/-- No link point can have an extra incidence off `L₀`. -/
theorem no_extra_off_L0 (R : IsRigidSingletonLine E L0) (y : LinkPoint) (p : Fin 13)
    (hoff : pg23Mem L0 p = false) :
    L.mem y (E.fromPG p) = pg23Mem (E.baseLine y) p := by
  have hz : extraOn E p = 0 := R.extraOn_off p hoff
  have hyz := sumFin_eq_zero_iff.mp hz y
  cases hbl : pg23Mem (E.baseLine y) p
  · cases hm : L.mem y (E.fromPG p)
    · rfl
    · simp [hbl, hm] at hyz
  · exact E.contains_line y p hbl

/-- Any point with `baseLine w = L₀` (the unique singleton) has degree exactly 4. -/
theorem singleton_deg4 (R : IsRigidSingletonLine E L0) (w : LinkPoint) (hw : E.baseLine w = L0) :
    countFin 13 (fun b => L.mem w b) = 4 := by
  rw [← countFin_bijection E.fromPG E.toPG E.right_inv E.left_inv (fun b => L.mem w b)]
  have heq : countFin 13 (fun p => L.mem w (E.fromPG p)) =
      countFin 13 (fun p => pg23Mem L0 p) := by
    apply countFin_congr
    intro p
    cases hp : pg23Mem L0 p
    · rw [no_extra_off_L0 R w p hp, hw, hp]
    · exact E.contains_line w p (by rw [hw]; exact hp)
  rw [heq]
  exact pg23_line_card L0

/-- Every link point `y` has degree equal to `4 + (# of r : Fin 4 where y is extra on pg23LinePt L0 r)`. -/
theorem point_deg_eq_four_add_dirtyExtra (R : IsRigidSingletonLine E L0) (y : LinkPoint) :
    countFin 13 (fun b => L.mem y b) =
    4 + count4 (fun r => L.mem y (E.fromPG (pg23LinePt L0 r)) &&
                         !(pg23Mem (E.baseLine y) (pg23LinePt L0 r))) := by
  rw [← countFin_bijection E.fromPG E.toPG E.right_inv E.left_inv (fun b => L.mem y b)]
  have hsplit :
      countFin 13 (fun p => L.mem y (E.fromPG p)) =
      countFin 13 (fun p => pg23Mem (E.baseLine y) p) +
      sumFin 13 (fun p => if L.mem y (E.fromPG p) && !(pg23Mem (E.baseLine y) p) then 1 else 0) := by
    unfold countFin
    rw [← sumFin_add]
    apply sumFin_congr
    intro p
    cases hbl : pg23Mem (E.baseLine y) p
    · cases hm : L.mem y (E.fromPG p) <;> simp [hbl, hm]
    · have hm := E.contains_line y p hbl
      simp [hbl, hm]
  rw [hsplit, pg23_line_card (E.baseLine y)]
  congr 1
  have honly :
      sumFin 13 (fun p => if L.mem y (E.fromPG p) && !(pg23Mem (E.baseLine y) p) then 1 else 0) =
      sumFin 13 (fun p => if pg23Mem L0 p then
        (if L.mem y (E.fromPG p) && !(pg23Mem (E.baseLine y) p) then 1 else 0) else 0) := by
    apply sumFin_congr
    intro p
    cases hp : pg23Mem L0 p
    · simp only [Bool.false_eq_true, ↓reduceIte]
      rw [no_extra_off_L0 R y p hp]
      cases pg23Mem (E.baseLine y) p <;> simp
    · simp
  rw [honly, sumFin_pg23_line L0]
  rfl

/-- For each dirty position `r : Fin 4`, exactly 6 non-singleton points have their base line
passing through `pg23LinePt L0 r`. -/
theorem count_inA_eq_six (R : IsRigidSingletonLine E L0) (r : Fin 4) :
    countFin 25 (fun y => decide (E.baseLine y ≠ L0) &&
                          pg23Mem (E.baseLine y) (pg23LinePt L0 r)) = 6 := by
  let p := pg23LinePt L0 r
  have hp : pg23Mem L0 p = true := pg23LinePt_mem L0 r
  have hinc := point_incidence E p
  rw [R.extraOn_on p hp] at hinc
  -- Split `sum_{l ∋ p} lineMult l` at `l = L0`
  have hsplit := sumFin_sub_point L0 (fun l => if pg23Mem l p then lineMult E l else 0)
  rw [hp] at hsplit
  simp only [↓reduceIte, R.lineMult_L0] at hsplit
  have h6 : sumFin 13 (fun l => if decide (l ≠ L0) then
      (if pg23Mem l p then lineMult E l else 0) else 0) = 6 := by omega
  -- Swap sum over `l` and `y : Fin 25`
  have hswap :
      sumFin 13 (fun l => if decide (l ≠ L0) then
        (if pg23Mem l p then lineMult E l else 0) else 0) =
      countFin 25 (fun y => decide (E.baseLine y ≠ L0) && pg23Mem (E.baseLine y) p) := by
    have h1 :
        sumFin 13 (fun l => if decide (l ≠ L0) then
          (if pg23Mem l p then lineMult E l else 0) else 0) =
        sumFin 13 (fun l => sumFin 25 (fun y =>
          if decide (l ≠ L0) && pg23Mem l p && decide (E.baseLine y = l) then 1 else 0)) := by
      apply sumFin_congr
      intro l
      by_cases hne : l = L0
      · simp only [hne, ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, ↓reduceIte, Bool.false_and]
        symm
        exact sumFin_eq_zero_iff.mpr fun _ => rfl
      · cases hlp : pg23Mem l p
        · simp only [hne, ne_eq, not_false_eq_true, decide_true, hlp, Bool.and_false,
            Bool.false_eq_true, ↓reduceIte, Bool.false_and]
          symm
          exact sumFin_eq_zero_iff.mpr fun _ => rfl
        · simp only [hne, ne_eq, not_false_eq_true, decide_true, hlp, Bool.and_self,
            ↓reduceIte, Bool.true_and, lineMult, countFin]
    rw [h1, sumFin_comm]
    apply sumFin_congr
    intro y
    rw [sumFin_eq_single (E.baseLine y)]
    · simp
    · intro l hne
      simp [Ne.symm hne]
  rw [← hswap]
  exact h6

end RigidCorollaries

end C26
