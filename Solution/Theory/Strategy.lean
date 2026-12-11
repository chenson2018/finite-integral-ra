/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Theory.FiniteRep
public import Solution.Theory.Game

/-!
# Representations from local strategies

A finite relation algebra is representable when every finite network can be extended by a point
that witnesses any given cycle: this is a winning strategy for ∃ in the representation game
(`CycleCode.exists_rep_of_nets`).

Here the extension is given by a *local strategy*. To witness a cycle `(a, b, c)` on an edge
`(i, j)` labelled `c`, a new point `z` is added with `i → z` labelled `a` and `z → j` labelled
`b`, and for every other point `y` the label of `z → y` is a function `σ c a b p q` of the labels
`p` of `i → y` and `q` of `y → j` alone. Whether this always yields a network is a finite
condition on `σ`, `CycleCode.IsStrategy`, which `CycleCode.checkStrategy` decides.

The main results are `CycleCode.exists_rep_of_isStrategy` and
`IntegralAtom.representable_of_strategy`.
-/

@[expose] public section

namespace Cslib.RelationAlgebra

namespace CycleCode

variable (C : CycleCode)

/-- `(a, b)` is a pair of diversity atoms whose product contains the atom `c`. -/
def IsDefect (c a b : ℕ) : Prop :=
  c < C.k ∧ 0 < a ∧ a < C.k ∧ 0 < b ∧ b < C.k ∧ C.cyc a b c = true

/-- `(p, q)` are possible labels of `i → y` and `y → j`, for an edge `i → j` labelled `c` and a
point `y` that does not witness the cycle `(a, b, c)`. -/
def IsSide (c a b p q : ℕ) : Prop :=
  0 < p ∧ p < C.k ∧ 0 < q ∧ q < C.k ∧ C.cyc p q c = true ∧ ¬(p = a ∧ q = b)

/-- A local strategy: `σ c a b p q` is the label of `z → y`, where `z` is a new point witnessing
the cycle `(a, b, c)` on an edge `i → j`, and `p`, `q` are the labels of `i → y` and `y → j`. -/
structure IsStrategy (σ : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ) : Prop where
  pos {c a b p q : ℕ} : C.IsDefect c a b → C.IsSide c a b p q → 0 < σ c a b p q
  lt {c a b p q : ℕ} : C.IsDefect c a b → C.IsSide c a b p q → σ c a b p q < C.k
  left {c a b p q : ℕ} : C.IsDefect c a b → C.IsSide c a b p q →
    C.cyc a (σ c a b p q) p = true
  right {c a b p q : ℕ} : C.IsDefect c a b → C.IsSide c a b p q →
    C.cyc b (C.conv q) (σ c a b p q) = true
  pair {c a b p q p' q' r : ℕ} : C.IsDefect c a b → C.IsSide c a b p q → C.IsSide c a b p' q' →
    0 < r → r < C.k → C.cyc p r p' = true → C.cyc r q' q = true →
    C.cyc (σ c a b p q) r (σ c a b p' q') = true

/-- The label of `z → y`, for a new point `z` that witnesses the cycle `(a, b, N i j)`. -/
def newLabel (σ : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ) (N : ℕ → ℕ → ℕ) (i j a b y : ℕ) : ℕ :=
  if y = i then C.conv a else if y = j then b else σ (N i j) a b (N i y) (N y j)

/-- The extension of a network on the points below `n` by the point `n`, which witnesses the
cycle `(a, b, N i j)`. -/
def extend (σ : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ) (n : ℕ) (N : ℕ → ℕ → ℕ) (i j a b : ℕ) : ℕ → ℕ → ℕ :=
  fun x y =>
    if x < n then (if y < n then N x y else C.conv (C.newLabel σ N i j a b x))
    else (if y < n then C.newLabel σ N i j a b y else 0)

variable {C}

section Extend

variable {σ : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ} {n : ℕ} {N : ℕ → ℕ → ℕ} {i j a b : ℕ}

theorem newLabel_left : C.newLabel σ N i j a b i = C.conv a := by
  simp only [newLabel, ↓reduceIte]

theorem newLabel_right {y : ℕ} (hyi : y ≠ i) (hyj : y = j) : C.newLabel σ N i j a b y = b := by
  subst hyj
  simp only [newLabel, hyi, ↓reduceIte]

theorem newLabel_other {y : ℕ} (hyi : y ≠ i) (hyj : y ≠ j) :
    C.newLabel σ N i j a b y = σ (N i j) a b (N i y) (N y j) := by
  simp only [newLabel, hyi, hyj, ↓reduceIte]

theorem extend_of_lt {x y : ℕ} (hx : x < n) (hy : y < n) :
    C.extend σ n N i j a b x y = N x y := by
  simp only [extend, hx, hy, ↓reduceIte]

theorem extend_right {x y : ℕ} (hx : x < n) (hy : ¬y < n) :
    C.extend σ n N i j a b x y = C.conv (C.newLabel σ N i j a b x) := by
  simp only [extend, hx, hy, ↓reduceIte]

theorem extend_left {x y : ℕ} (hx : ¬x < n) (hy : y < n) :
    C.extend σ n N i j a b x y = C.newLabel σ N i j a b y := by
  simp only [extend, hx, hy, ↓reduceIte]

theorem extend_new {x y : ℕ} (hx : ¬x < n) (hy : ¬y < n) : C.extend σ n N i j a b x y = 0 := by
  simp only [extend, hx, hy, ↓reduceIte]

variable (hC : C.Lawful) (hσ : C.IsStrategy σ) (hN : C.IsNet n N) (hi : i < n) (hj : j < n)
  (hd : C.IsDefect (N i j) a b) (hw : ∀ z < n, ¬(N i z = a ∧ N z j = b))

include hC hN hi hj hd in
private theorem conv_a_eq_b (hij : i = j) : C.conv a = b := by
  obtain ⟨-, -, ha, -, hb, hab⟩ := hd
  subst hij
  rw [hN.self hi] at hab
  exact ((hC.cyc_zero ha hb).mp hab).symm

include hN hi hj hw in
private theorem isSide {y : ℕ} (hy : y < n) (hyi : y ≠ i) (hyj : y ≠ j) :
    C.IsSide (N i j) a b (N i y) (N y j) :=
  ⟨hN.pos hi hy (Ne.symm hyi), hN.lt hi hy, hN.pos hy hj hyj, hN.lt hy hj, hN.cyc hi hj hy, hw y hy⟩

include hC hσ hN hi hj hd hw in
private theorem newLabel_pos_lt {y : ℕ} (hy : y < n) :
    0 < C.newLabel σ N i j a b y ∧ C.newLabel σ N i j a b y < C.k := by
  obtain ⟨-, ha, ha', hb, hb', -⟩ := id hd
  by_cases h₁ : y = i
  · subst h₁
    rw [newLabel_left]
    exact ⟨Nat.pos_of_ne_zero fun h => ha.ne' ((hC.conv_eq_zero_iff ha').mp h), hC.conv_lt ha'⟩
  by_cases h₂ : y = j
  · rw [newLabel_right h₁ h₂]
    exact ⟨hb, hb'⟩
  · rw [newLabel_other h₁ h₂]
    exact ⟨hσ.pos hd (isSide hN hi hj hw hy h₁ h₂), hσ.lt hd (isSide hN hi hj hw hy h₁ h₂)⟩

include hC hσ hN hi hj hd hw in
/-- The triangles through the new point and two old points are cycles. -/
private theorem cyc_newLabel {z y : ℕ} (hz : z < n) (hy : y < n) :
    C.cyc (C.newLabel σ N i j a b z) (N z y) (C.newLabel σ N i j a b y) = true := by
  obtain ⟨hc, ha, ha', hb, hb', hab⟩ := id hd
  have hca := hC.conv_lt ha'
  by_cases hzy : z = y
  · subst hzy
    rw [hN.self hz]
    exact (hC.cyc_zero_right (newLabel_pos_lt hC hσ hN hi hj hd hw hz).2
      (newLabel_pos_lt hC hσ hN hi hj hd hw hz).2).mpr rfl
  have side {y : ℕ} (hy : y < n) (h₁ : y ≠ i) (h₂ : y ≠ j) := isSide hN hi hj hw hy h₁ h₂
  by_cases hzi : z = i
  · -- the triangle `z, i, y`
    have hyi : y ≠ i := fun h => hzy (hzi.trans h.symm)
    rw [hzi, newLabel_left]
    by_cases hyj : y = j
    · rw [newLabel_right hyi hyj, hyj]
      exact hC.cyc_left ha' hb' hc hab
    · rw [newLabel_other hyi hyj]
      exact hC.cyc_left ha' (hσ.lt hd (side hy hyi hyj)) (hN.lt hi hy)
        (hσ.left hd (side hy hyi hyj))
  by_cases hzj : z = j
  · -- the triangle `z, j, y`
    have hyj : y ≠ j := fun h => hzy (hzj.trans h.symm)
    rw [newLabel_right hzi hzj, hzj]
    by_cases hyi : y = i
    · rw [hyi, newLabel_left]
      have h₁ := hC.cyc_right ha' hb' hc hab
      have h₂ := hC.cyc_conv hc (hC.conv_lt hb') ha' h₁
      rwa [hC.conv_conv hb', ← hN.conv hC hi hj] at h₂
    · rw [newLabel_other hyi hyj]
      have h := hσ.right hd (side hy hyi hyj)
      rwa [← hN.conv hC hy hj] at h
  rw [newLabel_other hzi hzj]
  have sz := side hz hzi hzj
  by_cases hyi : y = i
  · rw [hyi, newLabel_left]
    have h₁ := hC.cyc_right ha' (hσ.lt hd sz) (hN.lt hi hz) (hσ.left hd sz)
    have h₂ := hC.cyc_conv (hN.lt hi hz) (hC.conv_lt (hσ.lt hd sz)) ha' h₁
    rwa [hC.conv_conv (hσ.lt hd sz), ← hN.conv hC hi hz] at h₂
  by_cases hyj : y = j
  · rw [newLabel_right hyi hyj, hyj]
    have h := hC.cyc_right hb' (hC.conv_lt (hN.lt hz hj)) (hσ.lt hd sz) (hσ.right hd sz)
    rwa [hC.conv_conv (hN.lt hz hj)] at h
  · rw [newLabel_other hyi hyj]
    exact hσ.pair hd sz (side hy hyi hyj) (hN.pos hz hy hzy) (hN.lt hz hy) (hN.cyc hi hy hz)
      (hN.cyc hz hj hy)

include hC hσ hN hi hj hd hw in
/-- The extension of a network by a point witnessing a cycle that is not yet witnessed is a
network. -/
theorem isNet_extend : C.IsNet (n + 1) (C.extend σ n N i j a b) := by
  have hl {y : ℕ} (hy : y < n) := newLabel_pos_lt hC hσ hN hi hj hd hw hy
  have ht {z y : ℕ} (hz : z < n) (hy : y < n) := cyc_newLabel hC hσ hN hi hj hd hw hz hy
  refine ⟨fun {x y} hx hy => ?_, fun {x y} hx hy => ?_, fun {x y z} hx hy hz => ?_⟩
  · by_cases h₁ : x < n <;> by_cases h₂ : y < n
    · rw [extend_of_lt h₁ h₂]
      exact hN.lt h₁ h₂
    · rw [extend_right h₁ h₂]
      exact hC.conv_lt (hl h₁).2
    · rw [extend_left h₁ h₂]
      exact (hl h₂).2
    · rw [extend_new h₁ h₂]
      exact hC.pos
  · by_cases h₁ : x < n <;> by_cases h₂ : y < n
    · rw [extend_of_lt h₁ h₂]
      exact hN.eq_zero_iff h₁ h₂
    · rw [extend_right h₁ h₂, hC.conv_eq_zero_iff (hl h₁).2]
      constructor
      · exact fun h => absurd h (hl h₁).1.ne'
      · omega
    · rw [extend_left h₁ h₂]
      constructor
      · exact fun h => absurd h (hl h₂).1.ne'
      · omega
    · rw [extend_new h₁ h₂]
      constructor
      · omega
      · exact fun _ => rfl
  · by_cases h₁ : x < n <;> by_cases h₂ : y < n <;> by_cases h₃ : z < n
    · rw [extend_of_lt h₁ h₃, extend_of_lt h₃ h₂, extend_of_lt h₁ h₂]
      exact hN.cyc h₁ h₂ h₃
    · rw [extend_right h₁ h₃, extend_left h₃ h₂, extend_of_lt h₁ h₂]
      exact hC.cyc_left (hl h₁).2 (hN.lt h₁ h₂) (hl h₂).2 (ht h₁ h₂)
    · rw [extend_of_lt h₁ h₃, extend_right h₃ h₂, extend_right h₁ h₂]
      have h := hC.cyc_conv (hl h₃).2 (hN.lt h₃ h₁) (hl h₁).2 (ht h₃ h₁)
      rwa [← hN.conv hC h₃ h₁] at h
    · rw [extend_right h₁ h₃, extend_new h₃ h₂, extend_right h₁ h₂]
      exact (hC.cyc_zero_right (hC.conv_lt (hl h₁).2) (hC.conv_lt (hl h₁).2)).mpr rfl
    · rw [extend_left h₁ h₃, extend_of_lt h₃ h₂, extend_left h₁ h₂]
      exact ht h₃ h₂
    · rw [extend_new h₁ h₃, extend_left h₃ h₂, extend_left h₁ h₂]
      exact (hC.cyc_zero_left (hl h₂).2 (hl h₂).2).mpr rfl
    · rw [extend_left h₁ h₃, extend_right h₃ h₂, extend_new h₁ h₂]
      exact hC.cyc_conv_self (hl h₃).2
    · rw [extend_new h₁ h₃, extend_new h₃ h₂, extend_new h₁ h₂]
      exact (hC.cyc_zero_left hC.pos hC.pos).mpr rfl

include hC hN hi hj hd in
/-- The new point witnesses the cycle. -/
theorem extend_witness :
    C.extend σ n N i j a b i n = a ∧ C.extend σ n N i j a b n j = b := by
  obtain ⟨-, -, ha', -, -, -⟩ := id hd
  rw [extend_right hi (Nat.lt_irrefl n), extend_left (Nat.lt_irrefl n) hj, newLabel_left,
    hC.conv_conv ha']
  refine ⟨rfl, ?_⟩
  by_cases h : j = i
  · rw [h, newLabel_left]
    exact conv_a_eq_b hC hN hi hj hd h.symm
  · exact newLabel_right h rfl

end Extend

/-- A code with a local strategy has a network on a nonempty type: the networks on the points
below some number are closed under witnessing a cycle by a new point. -/
theorem exists_rep_of_isStrategy (hC : C.Lawful) {σ : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ}
    (hσ : C.IsStrategy σ) : ∃ (X : Type) (_ : Nonempty X), Nonempty (C.Rep X) := by
  refine exists_rep_of_nets hC C.IsNet ⟨1, fun _ _ => 0, ⟨fun _ _ => hC.pos,
    fun hx hy => ⟨fun _ => by omega, fun _ => rfl⟩,
    fun _ _ _ => (hC.cyc_zero_left hC.pos hC.pos).mpr rfl⟩, Nat.one_pos⟩ id ?_
  intro n N hN i j a b hi hj ha hb hab
  by_cases hw : ∃ z < n, N i z = a ∧ N z j = b
  · exact ⟨n, N, hN, le_rfl, fun _ _ _ _ => rfl, hw⟩
  have hlt := hN.lt hi hj
  have ha₀ : 0 < a := Nat.pos_of_ne_zero fun h => by
    subst h
    exact hw ⟨i, hi, hN.self hi, (hC.cyc_zero_left hb hlt).mp hab⟩
  have hb₀ : 0 < b := Nat.pos_of_ne_zero fun h => by
    subst h
    exact hw ⟨j, hj, (hC.cyc_zero_right ha hlt).mp hab, hN.self hj⟩
  have hd : C.IsDefect (N i j) a b := ⟨hlt, ha₀, ha, hb₀, hb, hab⟩
  exact ⟨n + 1, C.extend σ n N i j a b,
    isNet_extend hC hσ hN hi hj hd fun z hz h => hw ⟨z, hz, h⟩, n.le_succ,
    fun _ hx _ hy => extend_of_lt hx hy, n, n.lt_succ_self, extend_witness hC hN hi hj hd⟩

variable (C)

/-- `x` implies `y`. -/
def imp (x y : Bool) : Bool := !x || y

theorem imp_eq_true {x y : Bool} : imp x y = true ↔ (x = true → y = true) := by
  cases x <;> cases y <;> simp [imp]

/-- The strategy given by a number, in the format of `pack (k * k)`: row `(c * k + a) * k + b`
and column `p * k + q` hold `σ c a b p q`. -/
def sigma (S c a b p q : ℕ) : ℕ := digit S (((c * C.k + a) * C.k + b) * (C.k * C.k) + (p * C.k + q))

/-- Check that `S` is a local strategy. -/
def checkStrategy (S : ℕ) : Bool :=
  (List.range C.k).all fun c => (List.range C.k).all fun a => (List.range C.k).all fun b =>
    imp (decide (0 < a) && decide (0 < b) && C.cyc a b c) <|
    (List.range C.k).all fun p => (List.range C.k).all fun q =>
      imp (decide (0 < p) && decide (0 < q) && C.cyc p q c &&
        !(decide (p = a) && decide (q = b))) <|
      decide (0 < C.sigma S c a b p q) && decide (C.sigma S c a b p q < C.k) &&
        C.cyc a (C.sigma S c a b p q) p && C.cyc b (C.conv q) (C.sigma S c a b p q) &&
        (List.range C.k).all fun p' => (List.range C.k).all fun q' =>
          imp (decide (0 < p') && decide (0 < q') && C.cyc p' q' c &&
            !(decide (p' = a) && decide (q' = b))) <|
          (List.range C.k).all fun r =>
            imp (decide (0 < r) && C.cyc p r p' && C.cyc r q' q) <|
            C.cyc (C.sigma S c a b p q) r (C.sigma S c a b p' q')

variable {C}

theorem isStrategy_of_checkStrategy {S : ℕ} (h : C.checkStrategy S = true) :
    C.IsStrategy (C.sigma S) := by
  simp only [checkStrategy, List.all_eq_true, List.mem_range, imp_eq_true, Bool.and_eq_true,
    decide_eq_true_eq, Bool.not_eq_true', Bool.and_eq_false_iff, decide_eq_false_iff_not,
    and_imp] at h
  have key {c a b p q : ℕ} (hd : C.IsDefect c a b) (hs : C.IsSide c a b p q) :=
    h c hd.1 a hd.2.2.1 b hd.2.2.2.2.1 hd.2.1 hd.2.2.2.1 hd.2.2.2.2.2 p hs.2.1 q hs.2.2.2.1 hs.1
      hs.2.2.1 hs.2.2.2.2.1 (not_and_or.mp hs.2.2.2.2.2)
  exact
    { pos := fun hd hs => (key hd hs).1.1.1.1
      lt := fun hd hs => (key hd hs).1.1.1.2
      left := fun hd hs => (key hd hs).1.1.2
      right := fun hd hs => (key hd hs).1.2
      pair := fun hd hs hs' hr hr' h₁ h₂ =>
        (key hd hs).2 _ hs'.2.1 _ hs'.2.2.2.1 hs'.1 hs'.2.2.1 hs'.2.2.2.2.1
          (not_and_or.mp hs'.2.2.2.2.2) _ hr' hr h₁ h₂ }

end CycleCode

namespace IntegralAtom

variable {s n : ℕ}

/-- The complex algebra of `ofCycles g` is representable when there is a local strategy, given as
a list of rows of codes of atoms, that passes `CycleCode.checkStrategy`. -/
theorem representable_of_strategy {g : Finset (Cycle (Fin s) (Fin n))}
    [LawfulAtomStructure (ofCycles (g : Set (Cycle (Fin s) (Fin n))))] (t : List (List ℕ))
    (h : (cycleCode g).checkStrategy
      (CycleCode.pack ((1 + s + 2 * n) * (1 + s + 2 * n)) t) = true) :
    Representable (ComplexAlgebra (ofCycles (g : Set (Cycle (Fin s) (Fin n))))) :=
  (cycleCodeSound g).representable_iff.mpr <|
    CycleCode.exists_rep_of_isStrategy (cycleCodeSound g).lawful
      (CycleCode.isStrategy_of_checkStrategy h)

end IntegralAtom

end Cslib.RelationAlgebra
