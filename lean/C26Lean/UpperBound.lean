import C26Lean.Defs

/-!
# Explicit 39-Block Upper Bound: C(26, 9, 3) ≤ 39

Formalizes the 39-block `(26, 9, 3)`-covering design from `cover_26_9_3_39.txt`
(subtracting 1 from each 1-based label to map `{1..26}` to `Fin 26 = {0..25}`).

All finite checks use pure Lean kernel reduction (`decide`, never `native_decide`),
split by first point `a = 0, ..., 23`, and are proved to imply the ordinary
universally quantified covering condition `Covering26_9_3.covers`.
-/

namespace C26

/-- Explicit 0-indexed block membership predicate from `cover_26_9_3_39.txt`. -/
def cover39Mem (i : Fin 39) (p : Point) : Bool :=
  match i.val with
  | 0 => p.val == 1 || p.val == 6 || p.val == 12 || p.val == 13 || p.val == 18 || p.val == 19 || p.val == 20 || p.val == 22 || p.val == 23
  | 1 => p.val == 0 || p.val == 2 || p.val == 7 || p.val == 14 || p.val == 19 || p.val == 20 || p.val == 21 || p.val == 23 || p.val == 24
  | 2 => p.val == 1 || p.val == 3 || p.val == 8 || p.val == 15 || p.val == 20 || p.val == 21 || p.val == 22 || p.val == 24 || p.val == 25
  | 3 => p.val == 2 || p.val == 4 || p.val == 9 || p.val == 13 || p.val == 16 || p.val == 21 || p.val == 22 || p.val == 23 || p.val == 25
  | 4 => p.val == 3 || p.val == 5 || p.val == 10 || p.val == 13 || p.val == 14 || p.val == 17 || p.val == 22 || p.val == 23 || p.val == 24
  | 5 => p.val == 4 || p.val == 6 || p.val == 11 || p.val == 14 || p.val == 15 || p.val == 18 || p.val == 23 || p.val == 24 || p.val == 25
  | 6 => p.val == 5 || p.val == 7 || p.val == 12 || p.val == 13 || p.val == 15 || p.val == 16 || p.val == 19 || p.val == 24 || p.val == 25
  | 7 => p.val == 0 || p.val == 6 || p.val == 8 || p.val == 13 || p.val == 14 || p.val == 16 || p.val == 17 || p.val == 20 || p.val == 25
  | 8 => p.val == 1 || p.val == 7 || p.val == 9 || p.val == 13 || p.val == 14 || p.val == 15 || p.val == 17 || p.val == 18 || p.val == 21
  | 9 => p.val == 2 || p.val == 8 || p.val == 10 || p.val == 14 || p.val == 15 || p.val == 16 || p.val == 18 || p.val == 19 || p.val == 22
  | 10 => p.val == 3 || p.val == 9 || p.val == 11 || p.val == 15 || p.val == 16 || p.val == 17 || p.val == 19 || p.val == 20 || p.val == 23
  | 11 => p.val == 4 || p.val == 10 || p.val == 12 || p.val == 16 || p.val == 17 || p.val == 18 || p.val == 20 || p.val == 21 || p.val == 24
  | 12 => p.val == 0 || p.val == 5 || p.val == 11 || p.val == 17 || p.val == 18 || p.val == 19 || p.val == 21 || p.val == 22 || p.val == 25
  | 13 => p.val == 0 || p.val == 1 || p.val == 3 || p.val == 4 || p.val == 7 || p.val == 12 || p.val == 17 || p.val == 23 || p.val == 25
  | 14 => p.val == 0 || p.val == 1 || p.val == 2 || p.val == 4 || p.val == 5 || p.val == 8 || p.val == 13 || p.val == 18 || p.val == 24
  | 15 => p.val == 1 || p.val == 2 || p.val == 3 || p.val == 5 || p.val == 6 || p.val == 9 || p.val == 14 || p.val == 19 || p.val == 25
  | 16 => p.val == 2 || p.val == 3 || p.val == 4 || p.val == 6 || p.val == 7 || p.val == 10 || p.val == 13 || p.val == 15 || p.val == 20
  | 17 => p.val == 3 || p.val == 4 || p.val == 5 || p.val == 7 || p.val == 8 || p.val == 11 || p.val == 14 || p.val == 16 || p.val == 21
  | 18 => p.val == 4 || p.val == 5 || p.val == 6 || p.val == 8 || p.val == 9 || p.val == 12 || p.val == 15 || p.val == 17 || p.val == 22
  | 19 => p.val == 0 || p.val == 5 || p.val == 6 || p.val == 7 || p.val == 9 || p.val == 10 || p.val == 16 || p.val == 18 || p.val == 23
  | 20 => p.val == 1 || p.val == 6 || p.val == 7 || p.val == 8 || p.val == 10 || p.val == 11 || p.val == 17 || p.val == 19 || p.val == 24
  | 21 => p.val == 2 || p.val == 7 || p.val == 8 || p.val == 9 || p.val == 11 || p.val == 12 || p.val == 18 || p.val == 20 || p.val == 25
  | 22 => p.val == 0 || p.val == 3 || p.val == 8 || p.val == 9 || p.val == 10 || p.val == 12 || p.val == 13 || p.val == 19 || p.val == 21
  | 23 => p.val == 0 || p.val == 1 || p.val == 4 || p.val == 9 || p.val == 10 || p.val == 11 || p.val == 14 || p.val == 20 || p.val == 22
  | 24 => p.val == 1 || p.val == 2 || p.val == 5 || p.val == 10 || p.val == 11 || p.val == 12 || p.val == 15 || p.val == 21 || p.val == 23
  | 25 => p.val == 0 || p.val == 2 || p.val == 3 || p.val == 6 || p.val == 11 || p.val == 12 || p.val == 16 || p.val == 22 || p.val == 24
  | 26 => p.val == 1 || p.val == 3 || p.val == 10 || p.val == 11 || p.val == 13 || p.val == 16 || p.val == 18 || p.val == 20 || p.val == 25
  | 27 => p.val == 2 || p.val == 4 || p.val == 11 || p.val == 12 || p.val == 13 || p.val == 14 || p.val == 17 || p.val == 19 || p.val == 21
  | 28 => p.val == 0 || p.val == 3 || p.val == 5 || p.val == 12 || p.val == 14 || p.val == 15 || p.val == 18 || p.val == 20 || p.val == 22
  | 29 => p.val == 0 || p.val == 1 || p.val == 4 || p.val == 6 || p.val == 15 || p.val == 16 || p.val == 19 || p.val == 21 || p.val == 23
  | 30 => p.val == 1 || p.val == 2 || p.val == 5 || p.val == 7 || p.val == 16 || p.val == 17 || p.val == 20 || p.val == 22 || p.val == 24
  | 31 => p.val == 2 || p.val == 3 || p.val == 6 || p.val == 8 || p.val == 17 || p.val == 18 || p.val == 21 || p.val == 23 || p.val == 25
  | 32 => p.val == 3 || p.val == 4 || p.val == 7 || p.val == 9 || p.val == 13 || p.val == 18 || p.val == 19 || p.val == 22 || p.val == 24
  | 33 => p.val == 4 || p.val == 5 || p.val == 8 || p.val == 10 || p.val == 14 || p.val == 19 || p.val == 20 || p.val == 23 || p.val == 25
  | 34 => p.val == 5 || p.val == 6 || p.val == 9 || p.val == 11 || p.val == 13 || p.val == 15 || p.val == 20 || p.val == 21 || p.val == 24
  | 35 => p.val == 6 || p.val == 7 || p.val == 10 || p.val == 12 || p.val == 14 || p.val == 16 || p.val == 21 || p.val == 22 || p.val == 25
  | 36 => p.val == 0 || p.val == 7 || p.val == 8 || p.val == 11 || p.val == 13 || p.val == 15 || p.val == 17 || p.val == 22 || p.val == 23
  | 37 => p.val == 1 || p.val == 8 || p.val == 9 || p.val == 12 || p.val == 14 || p.val == 16 || p.val == 18 || p.val == 23 || p.val == 24
  | 38 => p.val == 0 || p.val == 2 || p.val == 9 || p.val == 10 || p.val == 15 || p.val == 17 || p.val == 19 || p.val == 24 || p.val == 25
  | _ => false

/-- Check whether block `i` covers the triple `(a, b, c)`. -/
def checkBlock (i : Fin 39) (a b c : Point) : Bool :=
  cover39Mem i a && cover39Mem i b && cover39Mem i c

/-- Scan block indices `< k` to find a block covering `(a, b, c)`. -/
def findBlockFrom (k : Nat) (a b c : Point) : Bool :=
  match k with
  | 0 => false
  | k' + 1 =>
    if h : k' < 39 then
      checkBlock ⟨k', h⟩ a b c || findBlockFrom k' a b c
    else
      findBlockFrom k' a b c

/-- Boolean checker for a single triple `(a, b, c)`. -/
def checkTriple (a b c : Point) : Bool :=
  findBlockFrom 39 a b c

theorem findBlockFrom_sound (k : Nat) (a b c : Point)
    (h : findBlockFrom k a b c = true) :
    ∃ i : Fin 39, cover39Mem i a = true ∧ cover39Mem i b = true ∧ cover39Mem i c = true := by
  induction k with
  | zero => contradiction
  | succ k' ih =>
    unfold findBlockFrom at h
    split at h
    · rename_i hk
      cases hb : checkBlock ⟨k', hk⟩ a b c
      · rw [hb, Bool.false_or] at h
        exact ih h
      · unfold checkBlock at hb
        simp only [Bool.and_eq_true] at hb
        exact ⟨⟨k', hk⟩, hb.1.1, hb.1.2, hb.2⟩
    · exact ih h

theorem checkTriple_sound (a b c : Point) (h : checkTriple a b c = true) :
    ∃ i : Fin 39, cover39Mem i a = true ∧ cover39Mem i b = true ∧ cover39Mem i c = true :=
  findBlockFrom_sound 39 a b c h

/-- Check `checkTriple a b p` for all `p : Point` with `b.val < p.val < c`. -/
def checkFromC (a b : Point) (c : Nat) : Bool :=
  match c with
  | 0 => true
  | c' + 1 =>
    if h : b.val < c' ∧ c' < 26 then
      checkTriple a b ⟨c', h.2⟩ && checkFromC a b c'
    else
      true

theorem checkFromC_sound (a b : Point) (c : Nat) (hc : c ≤ 26)
    (hcheck : checkFromC a b c = true) :
    ∀ p : Point, b.val < p.val → p.val < c → checkTriple a b p = true := by
  induction c with
  | zero =>
    intro p _ hlt
    omega
  | succ c' ih =>
    intro p hbp hpc
    have hc' : c' < 26 := by omega
    have hlt_or_eq : p.val < c' ∨ p.val = c' := by omega
    unfold checkFromC at hcheck
    have hcond : b.val < c' ∧ c' < 26 := ⟨by omega, hc'⟩
    rw [dif_pos hcond] at hcheck
    simp only [Bool.and_eq_true] at hcheck
    rcases hlt_or_eq with hlt | heq
    · exact ih (by omega) hcheck.2 p hbp hlt
    · have hp_eq : p = ⟨c', hc'⟩ := Fin.ext heq
      rw [hp_eq]
      exact hcheck.1

/-- Check `checkTriple a q r` for all `a.val < q.val < r.val < 26` with `q.val < b`. -/
def checkFromB (a : Point) (b : Nat) : Bool :=
  match b with
  | 0 => true
  | b' + 1 =>
    if h : a.val < b' ∧ b' < 26 then
      checkFromC a ⟨b', h.2⟩ 26 && checkFromB a b'
    else
      true

theorem checkFromB_sound (a : Point) (b : Nat) (hb : b ≤ 26)
    (hcheck : checkFromB a b = true) :
    ∀ q r : Point, a.val < q.val → q.val < r.val → q.val < b → checkTriple a q r = true := by
  induction b with
  | zero =>
    intro q _ _ _ hlt
    omega
  | succ b' ih =>
    intro q r haq hqr hqb
    have hb' : b' < 26 := by omega
    have hlt_or_eq : q.val < b' ∨ q.val = b' := by omega
    unfold checkFromB at hcheck
    have hcond : a.val < b' ∧ b' < 26 := ⟨by omega, hb'⟩
    rw [dif_pos hcond] at hcheck
    simp only [Bool.and_eq_true] at hcheck
    rcases hlt_or_eq with hlt | heq
    · exact ih (by omega) hcheck.2 q r haq hqr hlt
    · have hq_eq : q = ⟨b', hb'⟩ := Fin.ext heq
      rw [hq_eq]
      exact checkFromC_sound a ⟨b', hb'⟩ 26 (Nat.le_refl 26) hcheck.1 r (by dsimp; omega) r.isLt

/-- Checker for all ordered triples `(a, b, c)` starting at fixed first point `a`. -/
def checkFirst (a : Point) : Bool :=
  checkFromB a 26

theorem checkFirst_sound (a : Point) (hcheck : checkFirst a = true) :
    ∀ b c : Point, a.val < b.val → b.val < c.val →
      ∃ i : Fin 39, cover39Mem i a = true ∧ cover39Mem i b = true ∧ cover39Mem i c = true := by
  intro b c hab hbc
  exact checkTriple_sound a b c
    (checkFromB_sound a 26 (Nat.le_refl 26) hcheck b c hab hbc b.isLt)

/-- Kernel check that every block `i : Fin 39` has exact size 9. -/
def checkAllCards (k : Nat) : Bool :=
  match k with
  | 0 => true
  | k' + 1 =>
    if h : k' < 39 then
      (blockCard (cover39Mem ⟨k', h⟩) == 9) && checkAllCards k'
    else
      checkAllCards k'

theorem checkAllCards_sound (k : Nat) (hk : k ≤ 39) (hcheck : checkAllCards k = true) :
    ∀ i : Fin 39, i.val < k → blockCard (cover39Mem i) = 9 := by
  induction k with
  | zero =>
    intro i hi
    omega
  | succ k' ih =>
    intro i hi
    have hk' : k' < 39 := by omega
    unfold checkAllCards at hcheck
    rw [dif_pos hk'] at hcheck
    simp only [Bool.and_eq_true, beq_iff_eq] at hcheck
    have hlt_or_eq : i.val < k' ∨ i.val = k' := by omega
    rcases hlt_or_eq with hlt | heq
    · exact ih (by omega) hcheck.2 i hlt
    · have hi_eq : i = ⟨k', hk'⟩ := Fin.ext heq
      rw [hi_eq]
      exact hcheck.1

private theorem checkAllCards_39 : checkAllCards 39 = true := by decide

theorem cover39_card_eq : ∀ i : Fin 39, blockCard (cover39Mem i) = 9 :=
  fun i => checkAllCards_sound 39 (Nat.le_refl 39) checkAllCards_39 i i.isLt

/-! ### Split-by-first-point kernel checks (`a = 0, ..., 23`) -/

private theorem checkFirst_0 : checkFirst ⟨0, by decide⟩ = true := by decide
private theorem checkFirst_1 : checkFirst ⟨1, by decide⟩ = true := by decide
private theorem checkFirst_2 : checkFirst ⟨2, by decide⟩ = true := by decide
private theorem checkFirst_3 : checkFirst ⟨3, by decide⟩ = true := by decide
private theorem checkFirst_4 : checkFirst ⟨4, by decide⟩ = true := by decide
private theorem checkFirst_5 : checkFirst ⟨5, by decide⟩ = true := by decide
private theorem checkFirst_6 : checkFirst ⟨6, by decide⟩ = true := by decide
private theorem checkFirst_7 : checkFirst ⟨7, by decide⟩ = true := by decide
private theorem checkFirst_8 : checkFirst ⟨8, by decide⟩ = true := by decide
private theorem checkFirst_9 : checkFirst ⟨9, by decide⟩ = true := by decide
private theorem checkFirst_10 : checkFirst ⟨10, by decide⟩ = true := by decide
private theorem checkFirst_11 : checkFirst ⟨11, by decide⟩ = true := by decide
private theorem checkFirst_12 : checkFirst ⟨12, by decide⟩ = true := by decide
private theorem checkFirst_13 : checkFirst ⟨13, by decide⟩ = true := by decide
private theorem checkFirst_14 : checkFirst ⟨14, by decide⟩ = true := by decide
private theorem checkFirst_15 : checkFirst ⟨15, by decide⟩ = true := by decide
private theorem checkFirst_16 : checkFirst ⟨16, by decide⟩ = true := by decide
private theorem checkFirst_17 : checkFirst ⟨17, by decide⟩ = true := by decide
private theorem checkFirst_18 : checkFirst ⟨18, by decide⟩ = true := by decide
private theorem checkFirst_19 : checkFirst ⟨19, by decide⟩ = true := by decide
private theorem checkFirst_20 : checkFirst ⟨20, by decide⟩ = true := by decide
private theorem checkFirst_21 : checkFirst ⟨21, by decide⟩ = true := by decide
private theorem checkFirst_22 : checkFirst ⟨22, by decide⟩ = true := by decide
private theorem checkFirst_23 : checkFirst ⟨23, by decide⟩ = true := by decide

/-- Ordered-triple coverage for `cover39Mem`, combining the 24 per-first-point checks. -/
theorem cover39_covers_ordered :
    ∀ a b c : Point, a.val < b.val → b.val < c.val →
      ∃ i : Fin 39, cover39Mem i a = true ∧ cover39Mem i b = true ∧ cover39Mem i c = true := by
  intro a b c hab hbc
  rcases a with ⟨av, hav⟩
  match av, hav, hab, hbc with
  | 0, _, hab, hbc => exact checkFirst_sound ⟨0, by decide⟩ checkFirst_0 b c hab hbc
  | 1, _, hab, hbc => exact checkFirst_sound ⟨1, by decide⟩ checkFirst_1 b c hab hbc
  | 2, _, hab, hbc => exact checkFirst_sound ⟨2, by decide⟩ checkFirst_2 b c hab hbc
  | 3, _, hab, hbc => exact checkFirst_sound ⟨3, by decide⟩ checkFirst_3 b c hab hbc
  | 4, _, hab, hbc => exact checkFirst_sound ⟨4, by decide⟩ checkFirst_4 b c hab hbc
  | 5, _, hab, hbc => exact checkFirst_sound ⟨5, by decide⟩ checkFirst_5 b c hab hbc
  | 6, _, hab, hbc => exact checkFirst_sound ⟨6, by decide⟩ checkFirst_6 b c hab hbc
  | 7, _, hab, hbc => exact checkFirst_sound ⟨7, by decide⟩ checkFirst_7 b c hab hbc
  | 8, _, hab, hbc => exact checkFirst_sound ⟨8, by decide⟩ checkFirst_8 b c hab hbc
  | 9, _, hab, hbc => exact checkFirst_sound ⟨9, by decide⟩ checkFirst_9 b c hab hbc
  | 10, _, hab, hbc => exact checkFirst_sound ⟨10, by decide⟩ checkFirst_10 b c hab hbc
  | 11, _, hab, hbc => exact checkFirst_sound ⟨11, by decide⟩ checkFirst_11 b c hab hbc
  | 12, _, hab, hbc => exact checkFirst_sound ⟨12, by decide⟩ checkFirst_12 b c hab hbc
  | 13, _, hab, hbc => exact checkFirst_sound ⟨13, by decide⟩ checkFirst_13 b c hab hbc
  | 14, _, hab, hbc => exact checkFirst_sound ⟨14, by decide⟩ checkFirst_14 b c hab hbc
  | 15, _, hab, hbc => exact checkFirst_sound ⟨15, by decide⟩ checkFirst_15 b c hab hbc
  | 16, _, hab, hbc => exact checkFirst_sound ⟨16, by decide⟩ checkFirst_16 b c hab hbc
  | 17, _, hab, hbc => exact checkFirst_sound ⟨17, by decide⟩ checkFirst_17 b c hab hbc
  | 18, _, hab, hbc => exact checkFirst_sound ⟨18, by decide⟩ checkFirst_18 b c hab hbc
  | 19, _, hab, hbc => exact checkFirst_sound ⟨19, by decide⟩ checkFirst_19 b c hab hbc
  | 20, _, hab, hbc => exact checkFirst_sound ⟨20, by decide⟩ checkFirst_20 b c hab hbc
  | 21, _, hab, hbc => exact checkFirst_sound ⟨21, by decide⟩ checkFirst_21 b c hab hbc
  | 22, _, hab, hbc => exact checkFirst_sound ⟨22, by decide⟩ checkFirst_22 b c hab hbc
  | 23, _, hab, hbc => exact checkFirst_sound ⟨23, by decide⟩ checkFirst_23 b c hab hbc
  | 24, _, hab, hbc => dsimp at hab; have := c.isLt; omega
  | 25, _, hab, hbc => dsimp at hab; have := c.isLt; omega
  | n + 26, hav, _, _ => omega

/-- Explicit kernel-verified 39-block `(26, 9, 3)`-covering design. -/
def cover39 : Covering26_9_3 39 where
  blocks := cover39Mem
  card_eq := cover39_card_eq
  covers := covers_of_ordered cover39Mem cover39_covers_ordered

/-- Upper bound theorem: there exists a 39-block `(26, 9, 3)`-covering design. -/
theorem exists_covering_39 : Nonempty (Covering26_9_3 39) :=
  ⟨cover39⟩

end C26
