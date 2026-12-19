import C26Lean.Defs

/-!
# Finite Summation and Counting Utilities on `Fin n`

Self-contained pure Lean 4.19.0 utilities for summing and counting over `Fin n`
via `List.finRange n`, supporting double-counting swaps (`sumFin_comm`),
filtering/partitioning, monotonicity, and injection bounds.
-/

namespace C26

/-- Sum of `f : α → Nat` over a list. -/
def sumL {α : Type} (L : List α) (f : α → Nat) : Nat :=
  match L with
  | [] => 0
  | a :: as => f a + sumL as f

/-- Sum of `f : Fin n → Nat` over all elements of `Fin n`. -/
def sumFin (n : Nat) (f : Fin n → Nat) : Nat :=
  sumL (List.finRange n) f

/-- Count of elements `x : Fin n` satisfying `p x = true`. -/
def countFin (n : Nat) (p : Fin n → Bool) : Nat :=
  sumFin n (fun x => if p x then 1 else 0)

/-! ### Basic `sumL` lemmas -/

theorem sumL_nil {α : Type} (f : α → Nat) : sumL [] f = 0 := rfl

theorem sumL_cons {α : Type} (a : α) (as : List α) (f : α → Nat) :
    sumL (a :: as) f = f a + sumL as f := rfl

theorem sumL_append {α : Type} (L₁ L₂ : List α) (f : α → Nat) :
    sumL (L₁ ++ L₂) f = sumL L₁ f + sumL L₂ f := by
  induction L₁ with
  | nil => simp [sumL]
  | cons a as ih => simp [sumL, ih, Nat.add_assoc]

theorem sumL_zero {α : Type} (L : List α) : sumL L (fun _ => 0) = 0 := by
  induction L with
  | nil => rfl
  | cons _ as ih => simp [sumL, ih]

theorem sumL_const {α : Type} (L : List α) (c : Nat) :
    sumL L (fun _ => c) = L.length * c := by
  induction L with
  | nil => simp [sumL]
  | cons _ as ih =>
    simp only [sumL, List.length_cons, ih, Nat.add_mul, Nat.one_mul]
    omega

theorem sumL_congr {α : Type} {L : List α} {f g : α → Nat}
    (h : ∀ x, x ∈ L → f x = g x) : sumL L f = sumL L g := by
  induction L with
  | nil => rfl
  | cons a as ih =>
    simp only [sumL]
    rw [h a (List.mem_cons_self ..), ih (fun x hx => h x (List.mem_cons_of_mem a hx))]

theorem sumL_add {α : Type} (L : List α) (f g : α → Nat) :
    sumL L (fun x => f x + g x) = sumL L f + sumL L g := by
  induction L with
  | nil => simp [sumL]
  | cons a as ih =>
    simp only [sumL, ih]
    omega

theorem sumL_mul_left {α : Type} (L : List α) (c : Nat) (f : α → Nat) :
    sumL L (fun x => c * f x) = c * sumL L f := by
  induction L with
  | nil => simp [sumL]
  | cons a as ih =>
    simp only [sumL, ih, Nat.mul_add]

theorem sumL_le_sumL {α : Type} {L : List α} {f g : α → Nat}
    (h : ∀ x, x ∈ L → f x ≤ g x) : sumL L f ≤ sumL L g := by
  induction L with
  | nil => exact Nat.le_refl 0
  | cons a as ih =>
    simp only [sumL]
    have ha := h a (List.mem_cons_self ..)
    have has := ih (fun x hx => h x (List.mem_cons_of_mem a hx))
    omega

theorem sumL_comm {α β : Type} (L₁ : List α) (L₂ : List β) (f : α → β → Nat) :
    sumL L₁ (fun a => sumL L₂ (fun b => f a b)) =
    sumL L₂ (fun b => sumL L₁ (fun a => f a b)) := by
  induction L₁ with
  | nil => simp [sumL, sumL_zero]
  | cons a as ih =>
    simp only [sumL, ih, sumL_add]

theorem sumL_filter_one {α : Type} (L : List α) (p : α → Bool) :
    sumL L (fun x => if p x then 1 else 0) = (L.filter p).length := by
  induction L with
  | nil => rfl
  | cons a as ih =>
    cases hp : p a
    · simp [sumL, List.filter_cons, hp, ih]
    · simp only [sumL, List.filter_cons, hp, ↓reduceIte, List.length_cons, ih]
      omega

theorem sumL_filter {α : Type} (L : List α) (p : α → Bool) (f : α → Nat) :
    sumL (L.filter p) f = sumL L (fun x => if p x then f x else 0) := by
  induction L with
  | nil => rfl
  | cons a as ih =>
    cases hp : p a
    · simp [sumL, List.filter_cons, hp, ih]
    · simp [sumL, List.filter_cons, hp, ih]

theorem sumL_map {α β : Type} (L : List α) (g : α → β) (f : β → Nat) :
    sumL (L.map g) f = sumL L (fun x => f (g x)) := by
  induction L with
  | nil => rfl
  | cons a as ih => simp [sumL, ih]

theorem sumL_split_bool {α : Type} (L : List α) (p : α → Bool) (f : α → Nat) :
    sumL L f = sumL L (fun x => if p x then f x else 0) +
               sumL L (fun x => if !p x then f x else 0) := by
  induction L with
  | nil => simp [sumL]
  | cons a as ih =>
    cases hp : p a <;> simp only [sumL, hp, Bool.not_true, Bool.not_false,
      Bool.false_eq_true, ↓reduceIte] <;> omega

theorem single_le_sumL {α : Type} {L : List α} {a : α} (ha : a ∈ L) (f : α → Nat) :
    f a ≤ sumL L f := by
  induction L with
  | nil => cases ha
  | cons x xs ih =>
    simp only [sumL]
    cases List.mem_cons.mp ha with
    | inl h => subst h; omega
    | inr h => have := ih h; omega

theorem sumL_eq_zero_iff {α : Type} {L : List α} {f : α → Nat} :
    sumL L f = 0 ↔ ∀ x, x ∈ L → f x = 0 := by
  induction L with
  | nil => simp [sumL]
  | cons x xs ih =>
    simp only [sumL, Nat.add_eq_zero_iff, ih]
    constructor
    · rintro ⟨hx, hxs⟩ y hy
      cases List.mem_cons.mp hy with
      | inl h => subst h; exact hx
      | inr h => exact hxs y h
    · intro h
      exact ⟨h x (List.mem_cons_self ..), fun y hy => h y (List.mem_cons_of_mem x hy)⟩

theorem sumL_eq_single {α : Type} [DecidableEq α] {L : List α} (hnd : L.Nodup)
    {a : α} (ha : a ∈ L) (f : α → Nat) (hzero : ∀ x, x ∈ L → x ≠ a → f x = 0) :
    sumL L f = f a := by
  induction L with
  | nil => cases ha
  | cons x xs ih =>
    have hpair := List.pairwise_cons.mp hnd
    simp only [sumL]
    cases List.mem_cons.mp ha with
    | inl h =>
      subst h
      have hrest : sumL xs f = 0 :=
        sumL_eq_zero_iff.mpr fun y hy => hzero y (List.mem_cons_of_mem a hy) (fun heq => hpair.1 y hy heq.symm)
      omega
    | inr h =>
      have hxne : x ≠ a := fun heq => hpair.1 a h heq
      have hfx : f x = 0 := hzero x (List.mem_cons_self ..) hxne
      rw [hfx, Nat.zero_add]
      exact ih hpair.2 h (fun y hy hne => hzero y (List.mem_cons_of_mem x hy) hne)

theorem exists_of_sumL_pos {α : Type} {L : List α} {f : α → Nat} (h : 0 < sumL L f) :
    ∃ x, x ∈ L ∧ 0 < f x := by
  induction L with
  | nil => simp [sumL] at h
  | cons x xs ih =>
    simp only [sumL] at h
    by_cases hfx : 0 < f x
    · exact ⟨x, List.mem_cons_self .., hfx⟩
    · rcases ih (by omega) with ⟨y, hy, hfy⟩
      exact ⟨y, List.mem_cons_of_mem x hy, hfy⟩

theorem exists_of_sumL_gt_one {α : Type} [DecidableEq α] {L : List α} (hnd : L.Nodup)
    {p : α → Bool} (h : 1 < sumL L (fun x => if p x then 1 else 0)) :
    ∃ x y, x ∈ L ∧ y ∈ L ∧ x ≠ y ∧ p x = true ∧ p y = true := by
  induction L with
  | nil => simp [sumL] at h
  | cons x xs ih =>
    have hpair := List.pairwise_cons.mp hnd
    simp only [sumL] at h
    cases hx : p x
    · simp only [hx, Bool.false_eq_true, ↓reduceIte, Nat.zero_add] at h
      rcases ih hpair.2 h with ⟨a, b, ha, hb, hne, hpa, hpb⟩
      exact ⟨a, b, List.mem_cons_of_mem x ha, List.mem_cons_of_mem x hb, hne, hpa, hpb⟩
    · simp only [hx, ↓reduceIte] at h
      have hpos : 0 < sumL xs (fun z => if p z then 1 else 0) := by omega
      rcases exists_of_sumL_pos hpos with ⟨y, hy, hpy⟩
      have hpy' : p y = true := by
        cases hpyb : p y
        · simp [hpyb] at hpy
        · rfl
      have hne : x ≠ y := hpair.1 y hy
      exact ⟨x, y, List.mem_cons_self .., List.mem_cons_of_mem x hy, hne, hx, hpy'⟩

/-! ### `List.finRange` membership and `Nodup` for arbitrary `n` -/

theorem mem_finRange' {n : Nat} (x : Fin n) : x ∈ List.finRange n := by
  rw [List.mem_iff_getElem]
  refine ⟨x.val, by simp, ?_⟩
  simp

theorem nodup_finRange' (n : Nat) : (List.finRange n).Nodup := by
  induction n with
  | zero => simp [List.finRange]
  | succ n ih =>
    rw [List.finRange_succ]
    refine List.pairwise_cons.mpr ⟨?_, ?_⟩
    · intro y hy
      rw [List.mem_map] at hy
      rcases hy with ⟨z, _, rfl⟩
      intro heq
      have := congrArg Fin.val heq
      simp at this
    · exact List.pairwise_map.mpr (ih.imp fun h => fun heq => h (Fin.succ_inj.mp heq))

/-! ### `sumFin` and `countFin` lemmas -/

theorem sumFin_congr {n : Nat} {f g : Fin n → Nat} (h : ∀ x, f x = g x) :
    sumFin n f = sumFin n g :=
  sumL_congr fun x _ => h x

theorem sumFin_add {n : Nat} (f g : Fin n → Nat) :
    sumFin n (fun x => f x + g x) = sumFin n f + sumFin n g :=
  sumL_add (List.finRange n) f g

theorem sumFin_mul_left {n : Nat} (c : Nat) (f : Fin n → Nat) :
    sumFin n (fun x => c * f x) = c * sumFin n f :=
  sumL_mul_left (List.finRange n) c f

theorem sumFin_const (n c : Nat) : sumFin n (fun _ => c) = n * c := by
  unfold sumFin
  rw [sumL_const, List.length_finRange]

theorem sumFin_le_sumFin {n : Nat} {f g : Fin n → Nat} (h : ∀ x, f x ≤ g x) :
    sumFin n f ≤ sumFin n g :=
  sumL_le_sumL fun x _ => h x

theorem sumFin_comm (m n : Nat) (f : Fin m → Fin n → Nat) :
    sumFin m (fun i => sumFin n (fun j => f i j)) =
    sumFin n (fun j => sumFin m (fun i => f i j)) :=
  sumL_comm (List.finRange m) (List.finRange n) f

theorem sumFin_split_bool {n : Nat} (p : Fin n → Bool) (f : Fin n → Nat) :
    sumFin n f = sumFin n (fun x => if p x then f x else 0) +
                 sumFin n (fun x => if !p x then f x else 0) :=
  sumL_split_bool (List.finRange n) p f

theorem single_le_sumFin {n : Nat} (a : Fin n) (f : Fin n → Nat) :
    f a ≤ sumFin n f :=
  single_le_sumL (mem_finRange' a) f

theorem sumFin_eq_single {n : Nat} (a : Fin n) (f : Fin n → Nat)
    (hzero : ∀ x : Fin n, x ≠ a → f x = 0) :
    sumFin n f = f a :=
  sumL_eq_single (nodup_finRange' n) (mem_finRange' a) f (fun x _ hne => hzero x hne)

theorem sumFin_eq_zero_iff {n : Nat} {f : Fin n → Nat} :
    sumFin n f = 0 ↔ ∀ x : Fin n, f x = 0 := by
  unfold sumFin
  rw [sumL_eq_zero_iff]
  exact ⟨fun h x => h x (mem_finRange' x), fun h x _ => h x⟩

theorem countFin_eq_filter_length {n : Nat} (p : Fin n → Bool) :
    countFin n p = ((List.finRange n).filter p).length :=
  sumL_filter_one (List.finRange n) p

theorem blockCard_eq_countFin (B : Point → Bool) :
    blockCard B = countFin 26 B :=
  (countFin_eq_filter_length B).symm

theorem countFin_congr {n : Nat} {p q : Fin n → Bool} (h : ∀ x, p x = q x) :
    countFin n p = countFin n q :=
  sumFin_congr fun x => by rw [h x]

theorem countFin_le_countFin {n : Nat} {p q : Fin n → Bool}
    (h : ∀ x, p x = true → q x = true) :
    countFin n p ≤ countFin n q :=
  sumFin_le_sumFin fun x => by
    cases hp : p x
    · simp
    · simp [h x hp]

theorem countFin_le_n {n : Nat} (p : Fin n → Bool) : countFin n p ≤ n := by
  have h1 : countFin n p ≤ sumFin n (fun _ => 1) :=
    sumFin_le_sumFin fun x => by cases p x <;> simp
  rw [sumFin_const, Nat.mul_one] at h1
  exact h1

theorem countFin_add_compl {n : Nat} (p : Fin n → Bool) :
    countFin n p + countFin n (fun x => !p x) = n := by
  unfold countFin
  rw [← sumFin_add]
  have h : sumFin n (fun x => (if p x then 1 else 0) + (if !p x then 1 else 0)) =
      sumFin n (fun _ => 1) :=
    sumFin_congr fun x => by cases p x <;> rfl
  rw [h, sumFin_const, Nat.mul_one]

theorem countFin_eq_one_single {n : Nat} (a : Fin n) :
    countFin n (fun x => decide (x = a)) = 1 := by
  unfold countFin
  rw [sumFin_eq_single a]
  · simp
  · intro x hne
    simp [hne]

theorem countFin_ne_eq {n : Nat} (a : Fin n) :
    countFin n (fun x => decide (x ≠ a)) = n - 1 := by
  have h := countFin_add_compl (fun x : Fin n => decide (x = a))
  rw [countFin_eq_one_single a] at h
  have hcompl : countFin n (fun x => !(decide (x = a))) = countFin n (fun x => decide (x ≠ a)) :=
    countFin_congr fun x => by by_cases hx : x = a <;> simp [hx]
  rw [hcompl] at h
  omega

theorem exists_of_countFin_pos {n : Nat} {p : Fin n → Bool} (h : 0 < countFin n p) :
    ∃ x : Fin n, p x = true := by
  rcases exists_of_sumL_pos h with ⟨x, _, hx⟩
  refine ⟨x, ?_⟩
  cases hpx : p x
  · simp [hpx] at hx
  · rfl

theorem exists_two_of_countFin_gt_one {n : Nat} {p : Fin n → Bool} (h : 1 < countFin n p) :
    ∃ x y : Fin n, x ≠ y ∧ p x = true ∧ p y = true := by
  rcases exists_of_sumL_gt_one (nodup_finRange' n) h with ⟨x, y, _, _, hne, hpx, hpy⟩
  exact ⟨x, y, hne, hpx, hpy⟩

theorem eq_of_countFin_eq_one {n : Nat} {p : Fin n → Bool} (h : countFin n p = 1)
    {x y : Fin n} (hx : p x = true) (hy : p y = true) : x = y := by
  by_cases hxy : x = y
  · exact hxy
  · exfalso
    have hne : x ≠ y := hxy
    have hge : 2 ≤ countFin n p := by
      have h1 : sumFin n (fun z => if decide (z = x) || decide (z = y) then 1 else 0) ≤ countFin n p :=
        sumFin_le_sumFin fun z => by
          by_cases hzx : z = x
          · subst hzx; simp [hx]
          · by_cases hzy : z = y
            · subst hzy; simp [hy]
            · simp [hzx, hzy]
      have h2 : sumFin n (fun z => if decide (z = x) || decide (z = y) then 1 else 0) =
          sumFin n (fun z => (if decide (z = x) then 1 else 0) + (if decide (z = y) then 1 else 0)) :=
        sumFin_congr fun z => by
          by_cases hzx : z = x
          · subst hzx; simp [hne]
          · by_cases hzy : z = y
            · subst hzy; simp [hzx]
            · simp [hzx, hzy]
      rw [h2, sumFin_add] at h1
      have cx : sumFin n (fun z => if decide (z = x) then 1 else 0) = 1 := countFin_eq_one_single x
      have cy : sumFin n (fun z => if decide (z = y) then 1 else 0) = 1 := countFin_eq_one_single y
      omega
    omega

theorem sumFin_bijection {m n : Nat} (f : Fin m → Fin n) (g : Fin n → Fin m)
    (hfg : ∀ x, g (f x) = x) (hgf : ∀ y, f (g y) = y) (val : Fin n → Nat) :
    sumFin m (fun x => val (f x)) = sumFin n val := by
  -- Double sum using indicator `decide (f x = y)`
  have h1 : sumFin m (fun x => val (f x)) =
      sumFin m (fun x => sumFin n (fun y => if decide (f x = y) then val y else 0)) :=
    sumFin_congr fun x => by
      symm
      rw [sumFin_eq_single (f x)]
      · simp
      · intro y hne
        simp [Ne.symm hne]
  rw [h1, sumFin_comm]
  apply sumFin_congr
  intro y
  rw [sumFin_eq_single (g y)]
  · simp [hgf y]
  · intro x hne
    have hne' : f x ≠ y := by
      intro heq
      apply hne
      rw [← hfg x, heq]
    simp [hne']

theorem countFin_bijection {m n : Nat} (f : Fin m → Fin n) (g : Fin n → Fin m)
    (hfg : ∀ x, g (f x) = x) (hgf : ∀ y, f (g y) = y) (p : Fin n → Bool) :
    countFin m (fun x => p (f x)) = countFin n p :=
  sumFin_bijection f g hfg hgf (fun y => if p y then 1 else 0)

theorem sumFin_sub_point {n : Nat} (a : Fin n) (f : Fin n → Nat) :
    sumFin n f = f a + sumFin n (fun x => if decide (x ≠ a) then f x else 0) := by
  have h := sumFin_split_bool (fun x : Fin n => decide (x = a)) f
  rw [h]
  congr 1
  · rw [sumFin_eq_single a]
    · simp
    · intro x hne; simp [hne]
  · exact sumFin_congr fun x => by by_cases hx : x = a <;> simp [hx]

end C26
