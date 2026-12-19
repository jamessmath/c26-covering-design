import C26Lean.Defs
import C26Lean.FinSum
import C26Lean.Counting

/-!
# Dual `(25, 8, 2)`-Covering Links (`Link13`) from `Covering26_9_3 38`

Defines `Link13` (a dual `(25, 8, 2)`-covering design on 13 blocks: 25 pairwise-intersecting
subsets of `Fin 13`, each of size ≥ 4, with every element of `Fin 13` in exactly 8 subsets)
and constructs `mkLink13 C x hx : Link13` for every degree-13 point `x` of `C : Covering26_9_3 38`,
together with exact incidence bridges to `pairMult` and `tripleMult`.
-/

namespace C26

/-- The 13 blocks of a degree-13 link. -/
abbrev LinkBlock := Fin 13

/-- The 25 points of a degree-13 link (`V \ {x}`). -/
abbrev LinkPoint := Fin 25

/-- A dual `(25, 8, 2)`-covering design on 13 blocks:
25 subsets of `Fin 13` (indexed by `Fin 25`), pairwise intersecting, each of size ≥ 4,
such that every block in `Fin 13` belongs to exactly 8 subsets. -/
structure Link13 where
  mem : LinkPoint → LinkBlock → Bool
  intersecting : ∀ y z : LinkPoint, ∃ b : LinkBlock, mem y b = true ∧ mem z b = true
  block_deg8 : ∀ b : LinkBlock, countFin 25 (fun y => mem y b) = 8
  point_ge4 : ∀ y : LinkPoint, 4 ≤ countFin 13 (fun b => mem y b)

/-! ### Bijection between `Fin 25` and `V \ {x}` -/

/-- Map `Fin 25` bijectively onto `{y : Point | y ≠ x}`. -/
def otherPoint (x : Point) (k : LinkPoint) : Point :=
  if h : k.val < x.val then ⟨k.val, by omega⟩ else ⟨k.val + 1, by omega⟩

/-- Inverse map from `{y : Point | y ≠ x}` to `Fin 25`. -/
def idxOfOther (x y : Point) (h : y ≠ x) : LinkPoint :=
  if hlt : y.val < x.val then
    ⟨y.val, by omega⟩
  else
    ⟨y.val - 1, by
      have hne : y.val ≠ x.val := fun heq => h (Fin.ext heq)
      omega⟩

theorem otherPoint_ne (x : Point) (k : LinkPoint) : otherPoint x k ≠ x := by
  unfold otherPoint
  split
  · rename_i hlt
    intro heq
    have := congrArg Fin.val heq
    dsimp at this
    omega
  · rename_i hge
    intro heq
    have := congrArg Fin.val heq
    dsimp at this
    omega

theorem otherPoint_idxOfOther (x y : Point) (h : y ≠ x) :
    otherPoint x (idxOfOther x y h) = y := by
  have hne : y.val ≠ x.val := fun heq => h (Fin.ext heq)
  unfold idxOfOther otherPoint
  by_cases hlt : y.val < x.val
  · simp [hlt]
  · simp only [hlt, ↓reduceDIte]
    have hge : ¬ (y.val - 1 < x.val) := by omega
    simp only [hge, ↓reduceDIte]
    apply Fin.ext
    dsimp
    omega

theorem idxOfOther_otherPoint (x : Point) (k : LinkPoint) :
    idxOfOther x (otherPoint x k) (otherPoint_ne x k) = k := by
  unfold otherPoint idxOfOther
  by_cases hlt : k.val < x.val
  · simp [hlt]
  · simp only [hlt, ↓reduceDIte]
    have hge : ¬ (k.val + 1 < x.val) := by omega
    simp only [hge, ↓reduceDIte]
    apply Fin.ext
    simp

theorem otherPoint_inj (x : Point) {k₁ k₂ : LinkPoint}
    (h : otherPoint x k₁ = otherPoint x k₂) : k₁ = k₂ := by
  have h1 := idxOfOther_otherPoint x k₁
  have h2 := idxOfOther_otherPoint x k₂
  rw [← h1, ← h2]
  simp only [h]

/-- Summing over `Fin 25` via `otherPoint x` equals summing over `{y : Point | y ≠ x}`. -/
theorem sumFin_otherPoint (x : Point) (val : Point → Nat) :
    sumFin 25 (fun k => val (otherPoint x k)) =
    sumFin 26 (fun y => if decide (y ≠ x) then val y else 0) := by
  have h1 : sumFin 25 (fun k => val (otherPoint x k)) =
      sumFin 25 (fun k => sumFin 26 (fun y => if decide (otherPoint x k = y) then val y else 0)) :=
    sumFin_congr fun k => by
      symm
      rw [sumFin_eq_single (otherPoint x k)]
      · simp
      · intro y hne; simp [Ne.symm hne]
  rw [h1, sumFin_comm]
  apply sumFin_congr
  intro y
  by_cases hyx : y = x
  · subst hyx
    simp only [ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, ↓reduceIte]
    exact sumFin_eq_zero_iff.mpr fun k => by simp [otherPoint_ne y k]
  · simp only [hyx, ne_eq, not_false_eq_true, decide_true, ↓reduceIte]
    rw [sumFin_eq_single (idxOfOther x y hyx)]
    · simp [otherPoint_idxOfOther x y hyx]
    · intro k hne
      have hne' : otherPoint x k ≠ y := by
        intro heq
        apply hne
        rw [← idxOfOther_otherPoint x k]
        congr 1
      simp [hne']

theorem countFin_otherPoint (x : Point) (p : Point → Bool) :
    countFin 25 (fun k => p (otherPoint x k)) =
    countFin 26 (fun y => decide (y ≠ x) && p y) := by
  unfold countFin
  rw [sumFin_otherPoint x (fun y => if p y then 1 else 0)]
  exact sumFin_congr fun y => by by_cases hyx : y = x <;> cases hp : p y <;> simp [hyx, hp]

/-! ### Bijection between `Fin 13` and blocks incident to a regular point `x` -/

/-- Helper: summing `f (L[i])` over `i : Fin L.length` equals `sumL L f`. -/
theorem sumFin_getElem {α : Type} (L : List α) (f : α → Nat) :
    sumFin L.length (fun i => f (L[i.val]'i.isLt)) = sumL L f := by
  induction L with
  | nil => rfl
  | cons a as ih =>
    unfold sumFin at ih ⊢
    change sumL (List.finRange (as.length + 1)) (fun i => f ((a :: as)[i.val]'i.isLt)) = sumL (a :: as) f
    rw [List.finRange_succ, sumL_cons, sumL_map]
    simp only [Fin.val_zero, List.getElem_cons_zero, Fin.val_succ, List.getElem_cons_succ, sumL_cons]
    rw [ih]

/-- Filtered list of block indices containing point `x`. -/
def incBlocks (C : Covering26_9_3 38) (x : Point) : List (Fin 38) :=
  (List.finRange 38).filter (fun i => C.blocks i x)

theorem incBlocks_length (C : Covering26_9_3 38) (x : Point) (hx : deg C x = 13) :
    (incBlocks C x).length = 13 := by
  unfold incBlocks
  rw [← countFin_eq_filter_length]
  exact hx

theorem incBlocks_nodup (C : Covering26_9_3 38) (x : Point) :
    (incBlocks C x).Nodup :=
  (nodup_finRange' 38).filter _

/-- Map `Fin 13` bijectively onto the 13 blocks containing a regular point `x`. -/
def linkBlock (C : Covering26_9_3 38) (x : Point) (hx : deg C x = 13) (b : LinkBlock) : Fin 38 :=
  (incBlocks C x)[b.val]'(by rw [incBlocks_length C x hx]; exact b.isLt)

theorem linkBlock_mem_x (C : Covering26_9_3 38) (x : Point) (hx : deg C x = 13) (b : LinkBlock) :
    C.blocks (linkBlock C x hx b) x = true := by
  have hmem : linkBlock C x hx b ∈ incBlocks C x := List.getElem_mem _
  unfold incBlocks at hmem
  exact (List.mem_filter.mp hmem).2

theorem exists_linkBlock (C : Covering26_9_3 38) (x : Point) (hx : deg C x = 13)
    {i : Fin 38} (hi : C.blocks i x = true) :
    ∃ b : LinkBlock, linkBlock C x hx b = i := by
  have hmem : i ∈ incBlocks C x := List.mem_filter.mpr ⟨mem_finRange' i, hi⟩
  rcases List.mem_iff_getElem.mp hmem with ⟨k, hk, hget⟩
  have hk13 : k < 13 := by rw [← incBlocks_length C x hx]; exact hk
  exact ⟨⟨k, hk13⟩, hget⟩

/-- Counting over `Fin 13` via `linkBlock` equals counting over all blocks containing `x`. -/
theorem sumFin_linkBlock (C : Covering26_9_3 38) (x : Point) (hx : deg C x = 13)
    (val : Fin 38 → Nat) :
    sumFin 13 (fun b => val (linkBlock C x hx b)) =
    sumFin 38 (fun i => if C.blocks i x then val i else 0) := by
  have hlen : (incBlocks C x).length = 13 := incBlocks_length C x hx
  have h1 : sumFin 13 (fun b => val (linkBlock C x hx b)) =
      sumFin (incBlocks C x).length (fun b => val ((incBlocks C x)[b.val]'b.isLt)) := by
    refine sumFin_bijection
      (fun b : Fin 13 => ⟨b.val, by omega⟩)
      (fun b : Fin (incBlocks C x).length => ⟨b.val, by omega⟩)
      (fun b => Fin.ext rfl)
      (fun b => Fin.ext rfl)
      (fun b => val ((incBlocks C x)[b.val]'b.isLt))
  rw [h1, sumFin_getElem]
  unfold incBlocks sumFin
  exact sumL_filter (List.finRange 38) (fun i => C.blocks i x) val

theorem countFin_linkBlock (C : Covering26_9_3 38) (x : Point) (hx : deg C x = 13)
    (q : Fin 38 → Bool) :
    countFin 13 (fun b => q (linkBlock C x hx b)) =
    countFin 38 (fun i => C.blocks i x && q i) := by
  unfold countFin
  rw [sumFin_linkBlock C x hx (fun i => if q i then 1 else 0)]
  exact sumFin_congr fun i => by cases hx' : C.blocks i x <;> cases hq : q i <;> simp [hx', hq]

/-! ### Construction of `Link13` for any degree-13 point `x` -/

/-- Dual `(25, 8, 2)`-covering link of a degree-13 point `x` in `C : Covering26_9_3 38`. -/
def mkLink13 (C : Covering26_9_3 38) (x : Point) (hx : deg C x = 13) : Link13 where
  mem y b := C.blocks (linkBlock C x hx b) (otherPoint x y)
  intersecting := by
    intro y z
    by_cases hyz : y = z
    · subst hyz
      have hge : 4 ≤ countFin 13 (fun b => C.blocks (linkBlock C x hx b) (otherPoint x y)) := by
        rw [countFin_linkBlock C x hx (fun i => C.blocks i (otherPoint x y))]
        exact pairMult_ge_four C x (otherPoint x y) (Ne.symm (otherPoint_ne x y))
      rcases exists_of_countFin_pos (by omega : 0 < countFin 13 (fun b => C.blocks (linkBlock C x hx b) (otherPoint x y))) with ⟨b, hb⟩
      exact ⟨b, hb, hb⟩
    · have hne_pts : otherPoint x y ≠ otherPoint x z := fun h => hyz (otherPoint_inj x h)
      rcases C.covers x (otherPoint x y) (otherPoint x z)
        (Ne.symm (otherPoint_ne x y)) (Ne.symm (otherPoint_ne x z)) hne_pts with ⟨i, hix, hiy, hiz⟩
      rcases exists_linkBlock C x hx hix with ⟨b, rfl⟩
      exact ⟨b, hiy, hiz⟩
  block_deg8 := by
    intro b
    rw [countFin_otherPoint x (fun y => C.blocks (linkBlock C x hx b) y)]
    exact block_other_points_one C (linkBlock C x hx b) x (linkBlock_mem_x C x hx b)
  point_ge4 := by
    intro y
    rw [countFin_linkBlock C x hx (fun i => C.blocks i (otherPoint x y))]
    exact pairMult_ge_four C x (otherPoint x y) (Ne.symm (otherPoint_ne x y))

/-! ### Exact incidence bridges between `mkLink13 C x hx` and `C` -/

theorem mkLink13_mem (C : Covering26_9_3 38) (x : Point) (hx : deg C x = 13)
    (y : Point) (hyx : y ≠ x) (b : LinkBlock) :
    (mkLink13 C x hx).mem (idxOfOther x y hyx) b = C.blocks (linkBlock C x hx b) y := by
  simp [mkLink13, otherPoint_idxOfOther x y hyx]

theorem mkLink13_deg_eq_pairMult (C : Covering26_9_3 38) (x : Point) (hx : deg C x = 13)
    (y : Point) (hyx : y ≠ x) :
    countFin 13 (fun b => (mkLink13 C x hx).mem (idxOfOther x y hyx) b) = pairMult C x y := by
  have h1 : countFin 13 (fun b => (mkLink13 C x hx).mem (idxOfOther x y hyx) b) =
      countFin 13 (fun b => C.blocks (linkBlock C x hx b) y) :=
    countFin_congr fun b => mkLink13_mem C x hx y hyx b
  rw [h1, countFin_linkBlock C x hx (fun i => C.blocks i y)]
  rfl

theorem mkLink13_inter_eq_tripleMult (C : Covering26_9_3 38) (x : Point) (hx : deg C x = 13)
    (y z : Point) (hyx : y ≠ x) (hzx : z ≠ x) :
    countFin 13 (fun b =>
      (mkLink13 C x hx).mem (idxOfOther x y hyx) b &&
      (mkLink13 C x hx).mem (idxOfOther x z hzx) b) =
    tripleMult C x y z := by
  have h1 :
      countFin 13 (fun b =>
        (mkLink13 C x hx).mem (idxOfOther x y hyx) b &&
        (mkLink13 C x hx).mem (idxOfOther x z hzx) b) =
      countFin 13 (fun b => C.blocks (linkBlock C x hx b) y && C.blocks (linkBlock C x hx b) z) :=
    countFin_congr fun b => by rw [mkLink13_mem, mkLink13_mem]
  rw [h1, countFin_linkBlock C x hx (fun i => C.blocks i y && C.blocks i z)]
  unfold tripleMult
  exact countFin_congr fun i => by
    cases C.blocks i x <;> cases C.blocks i y <;> cases C.blocks i z <;> rfl

end C26
