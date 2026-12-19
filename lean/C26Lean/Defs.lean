/-!
# Core Definitions for C(26, 9, 3)

Defines a `(26, 9, 3)`-covering design with `b` blocks of size exactly 9 on `Fin 26`,
covering every triple of distinct points. Blocks are indexed by `Fin b`, so repeated
blocks are allowed (appropriate for the lower bound and padding).
-/

namespace C26

/-- The 26-element ground set `{0, ..., 25}`. -/
abbrev Point := Fin 26

/-- Exact cardinality of a decidable subset `B : Point → Bool` of `Fin 26`,
computed by filtering the duplicate-free canonical enumeration `List.finRange 26`. -/
def blockCard (B : Point → Bool) : Nat :=
  ((List.finRange 26).filter B).length

private theorem nodup_finRange26 : (List.finRange 26).Nodup := by decide

private theorem mem_finRange26 : ∀ p : Point, p ∈ List.finRange 26 := by decide

/-- `blockCard B = k` implies the existence of a duplicate-free list `L` of length `k`
whose elements are precisely `{p : Point | B p = true}`. -/
theorem blockCard_eq_imp_exists_nodup (B : Point → Bool) (k : Nat) (h : blockCard B = k) :
    ∃ L : List Point, L.Nodup ∧ L.length = k ∧ ∀ p : Point, p ∈ L ↔ B p = true := by
  refine ⟨(List.finRange 26).filter B, ?_, h, ?_⟩
  · exact nodup_finRange26.filter B
  · intro p
    simp [List.mem_filter, mem_finRange26 p]

/-- A `(26, 9, 3)`-covering design with `b` blocks on `Fin 26`.
Each block has size exactly 9, and every triple of pairwise distinct points
is contained in at least one block. Repeated blocks are permitted. -/
structure Covering26_9_3 (b : Nat) where
  blocks : Fin b → Point → Bool
  card_eq : ∀ i : Fin b, blockCard (blocks i) = 9
  covers : ∀ x y z : Point, x ≠ y → x ≠ z → y ≠ z →
    ∃ i : Fin b, blocks i x = true ∧ blocks i y = true ∧ blocks i z = true

/-- Helper: to show a block family covers every triple of pairwise distinct points,
it suffices to show it covers every strictly increasing triple `a.val < b.val < c.val`. -/
theorem covers_of_ordered {m : Nat} (blocks : Fin m → Point → Bool)
    (hord : ∀ a b c : Point, a.val < b.val → b.val < c.val →
      ∃ i : Fin m, blocks i a = true ∧ blocks i b = true ∧ blocks i c = true) :
    ∀ x y z : Point, x ≠ y → x ≠ z → y ≠ z →
      ∃ i : Fin m, blocks i x = true ∧ blocks i y = true ∧ blocks i z = true := by
  intro x y z hxy hxz hyz
  have hxy' : x.val ≠ y.val := fun h => hxy (Fin.ext h)
  have hxz' : x.val ≠ z.val := fun h => hxz (Fin.ext h)
  have hyz' : y.val ≠ z.val := fun h => hyz (Fin.ext h)
  rcases Nat.lt_or_gt_of_ne hxy' with h1 | h1
  · rcases Nat.lt_or_gt_of_ne hyz' with h2 | h2
    · -- x < y < z
      exact hord x y z h1 h2
    · rcases Nat.lt_or_gt_of_ne hxz' with h3 | h3
      · -- x < z < y
        rcases hord x z y h3 h2 with ⟨i, hx, hz, hy⟩
        exact ⟨i, hx, hy, hz⟩
      · -- z < x < y
        rcases hord z x y h3 h1 with ⟨i, hz, hx, hy⟩
        exact ⟨i, hx, hy, hz⟩
  · rcases Nat.lt_or_gt_of_ne hxz' with h2 | h2
    · -- y < x < z
      rcases hord y x z h1 h2 with ⟨i, hy, hx, hz⟩
      exact ⟨i, hx, hy, hz⟩
    · rcases Nat.lt_or_gt_of_ne hyz' with h3 | h3
      · -- y < z < x
        rcases hord y z x h3 h2 with ⟨i, hy, hz, hx⟩
        exact ⟨i, hx, hy, hz⟩
      · -- z < y < x
        rcases hord z y x h3 h1 with ⟨i, hz, hy, hx⟩
        exact ⟨i, hx, hy, hz⟩

/-- No `(26, 9, 3)`-covering design can have 0 blocks. -/
theorem no_covering_zero : ¬ Nonempty (Covering26_9_3 0) := by
  rintro ⟨C⟩
  have h := C.covers ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨2, by decide⟩
    (by decide) (by decide) (by decide)
  rcases h with ⟨i, _⟩
  exact Fin.elim0 i

/-- Padding lemma: since repeated blocks are allowed, any covering with `b` blocks
can be padded to any `b' ≥ b` blocks by repeating block `0`. -/
def Covering26_9_3.pad {b b' : Nat} (C : Covering26_9_3 b) (hle : b ≤ b') :
    Covering26_9_3 b' := by
  by_cases hb : b = 0
  · subst hb
    exact False.elim (no_covering_zero ⟨C⟩)
  · have hbpos : 0 < b := Nat.pos_of_ne_zero hb
    refine
      { blocks := fun j =>
          if hj : j.val < b then C.blocks ⟨j.val, hj⟩ else C.blocks ⟨0, hbpos⟩
        card_eq := ?_
        covers := ?_ }
    · intro j
      by_cases hj : j.val < b
      · simp [hj, C.card_eq]
      · simp [hj, C.card_eq]
    · intro x y z hxy hxz hyz
      rcases C.covers x y z hxy hxz hyz with ⟨i, hx, hy, hz⟩
      refine ⟨⟨i.val, Nat.lt_of_lt_of_le i.isLt hle⟩, ?_⟩
      simp [i.isLt, hx, hy, hz]

/-- Reduction to `b = 38`: if no 38-block covering exists, then no covering
with `b ≤ 38` blocks exists either. -/
theorem no_covering_le_38_of_no_38
    (h38 : ¬ Nonempty (Covering26_9_3 38)) {b : Nat} (hb : b ≤ 38) :
    ¬ Nonempty (Covering26_9_3 b) := by
  rintro ⟨C⟩
  exact h38 ⟨C.pad hb⟩

end C26
