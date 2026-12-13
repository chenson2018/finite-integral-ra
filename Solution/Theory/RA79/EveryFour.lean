/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Solution.Theory.RA79.CofiniteFour
import Mathlib.Order.Filter.Ultrafilter.Basic
import Mathlib.Order.Filter.AtTopBot.Finset
import Mathlib.Data.Fintype.Card

/-! # Disjoint finite obstructions and colour-pair matchings in 79₈₃ -/

@[expose] public section
namespace RACatalog.S0N2.RA79
open Filter Cslib.RelationAlgebra
variable {X : Type*} (M : code.Rep X)

variable [Nonempty X]

/-- Compactness off the union of all earlier samples gives a fresh finite
obstruction at each step. -/
theorem disjointFour :
    ∃ F : ℕ → Finset X, Pairwise (fun a b ↦ Disjoint (F a) (F b)) ∧
      ∀ n (k : X → Fin 3), ∃ x ∈ F n, ∃ y ∈ F n, Red (M.L x y) ∧ k x = k y := by
  classical
  suffices h : ∀ E : Finset X, ∃ G : Finset X,
      (∀ k : X → Fin 3, ∃ x ∈ G, ∃ y ∈ G, Red (M.L x y) ∧ k x = k y) ∧ Disjoint E G by
    obtain ⟨F,hit,d⟩ := exists_seq_of_forall_finset_exists'
      (fun G : Finset X ↦ ∀ k : X → Fin 3, ∃ x ∈ G, ∃ y ∈ G, Red (M.L x y) ∧ k x = k y)
      Disjoint (fun s _ ↦ by
        obtain ⟨G,hit,d⟩ := h (s.biUnion id)
        exact ⟨G,hit,fun A ha ↦ d.mono_left fun x hx ↦ Finset.mem_biUnion.mpr ⟨A,ha,hx⟩⟩)
    exact ⟨F,d,hit⟩
  intro E
  by_contra no
  have localCol (F : Finset X) : ∃ k : X → Fin 3, ∀ x ∈ F \ E, ∀ y ∈ F \ E,
      Red (M.L x y) → k x ≠ k y := by
    by_contra! bad
    exact no ⟨F \ E,bad,Finset.disjoint_sdiff⟩
  choose col good using localCol
  let U := Ultrafilter.of (atTop : Filter (Finset X))
  let f : Filter (Finset X) := U
  have : f.NeBot := inferInstanceAs (U : Filter (Finset X)).NeBot
  have mem (x : X) : ∀ᶠ F in f, x ∈ F :=
    ((eventually_ge_atTop ({x} : Finset X)).filter_mono (Ultrafilter.of_le _)).mono
      fun _ sub ↦ sub (Finset.mem_singleton_self x)
  have pick (x : X) : ∃ i, ∀ᶠ F in f, col F x = i :=
    Ultrafilter.eventually_exists_iff.mp (Eventually.of_forall fun F ↦ ⟨_,rfl⟩)
  choose k eq using pick
  apply noOffFinite M E k
  intro x y ox oy r e
  obtain ⟨F,hx,hy,a,b⟩ := ((mem x).and ((mem y).and ((eq x).and (eq y)))).exists
  exact good F x (Finset.mem_sdiff.mpr ⟨hx,ox⟩) y (Finset.mem_sdiff.mpr ⟨hy,oy⟩)
    r (a.trans (e.trans b.symm))

/-- Among the first n + 1 obstructions, at least one survives intact after
any deletion of at most n vertices. -/
theorem everyRobustFour (n : ℕ) :
    ∃ G : Finset X, ∀ E : Finset X, E.card ≤ n → ∀ k : X → Fin 3,
      ∃ x ∈ G, ∃ y ∈ G, x ∉ E ∧ y ∉ E ∧ Red (M.L x y) ∧ k x = k y := by
  classical
  obtain ⟨F,d,hit⟩ := disjointFour M
  refine ⟨(Finset.range (n+1)).biUnion F,fun E size k ↦ ?_⟩
  have free : ∃ i : Fin (n+1), Disjoint (F i) E := by
    by_contra! all
    have pick (i : Fin (n+1)) : ∃ x : E, x.val ∈ F i := by
      obtain ⟨x,hx,he⟩ := Finset.not_disjoint_iff.mp (all i)
      exact ⟨⟨x,he⟩,hx⟩
    choose x hx using pick
    have inj : Function.Injective x := by
      intro i j e
      by_contra ne
      exact Finset.disjoint_left.mp (d (mt Fin.ext ne)) (hx i) (e.symm ▸ hx j)
    have := Fintype.card_le_of_injective x inj
    simp only [Fintype.card_fin,Fintype.card_coe] at this
    omega
  obtain ⟨i,hi⟩ := free
  obtain ⟨x,hx,y,hy,r,e⟩ := hit i k
  have sub : F i ⊆ (Finset.range (n+1)).biUnion F :=
    fun _ h ↦ Finset.mem_biUnion.mpr ⟨i,Finset.mem_range.mpr i.isLt,h⟩
  exact ⟨x,sub hx,y,sub hy,Finset.disjoint_left.mp hi hx,Finset.disjoint_left.mp hi hy,r,e⟩

omit [Nonempty X] in
private theorem pairMatching {ι : Type*} (F : ι → Finset X)
    (d : Pairwise fun a b ↦ Disjoint (F a) (F b))
    (hit : ∀ n (k : X → Fin 3), ∃ x ∈ F n, ∃ y ∈ F n, Red (M.L x y) ∧ k x = k y)
    (k : X → Fin 4) (p : ∀ n, ∀ x ∈ F n, ∀ y ∈ F n, Red (M.L x y) → k x ≠ k y)
    (i j : Fin 4) (ij : i ≠ j) :
    ∃ x y : ι → X, Function.Injective x ∧ Function.Injective y ∧
      ∀ n, x n ∈ F n ∧ y n ∈ F n ∧ k (x n) = i ∧ k (y n) = j ∧ Red (M.L (x n) (y n)) := by
  -- Identify i with j, then close the gap in the palette at i.
  let merge (t : Fin 4) := if t = i then j else t
  have miss (t) : merge t ≠ i := by unfold merge; split <;> omega
  let f (t : Fin 4) : Fin 3 :=
    ⟨if merge t < i then (merge t).val else (merge t).val-1,by split <;> omega⟩
  have edge (n) : ∃ x y, x ∈ F n ∧ y ∈ F n ∧ k x = i ∧ k y = j ∧ Red (M.L x y) := by
    obtain ⟨x,a,y,b,r,h⟩ := hit n (fun z ↦ f (k z))
    have same : merge (k x) = merge (k y) := by
      have := miss (k x)
      have := miss (k y)
      have eq := congrArg Fin.val h
      simp only [f] at eq
      split_ifs at eq <;> omega
    have ne := p n x a y b r
    unfold merge at same
    split_ifs at same with u v
    · exact (ne (u.trans v.symm)).elim
    · exact ⟨x,y,a,b,u,same.symm,r⟩
    · exact ⟨y,x,b,a,by assumption,same,reverseRed M r⟩
    exact (ne same).elim
  choose x y h using edge
  have inj (z : ι → X) (mem : ∀ n, z n ∈ F n) : Function.Injective z := by
    intro a b e
    by_contra ne
    exact Finset.disjoint_left.mp (d ne) (mem a) (e.symm ▸ mem b)
  exact ⟨x,y,inj x (fun n ↦ (h n).1),inj y (fun n ↦ (h n).2.1),h⟩

/-- Every pair of colour classes of a proper four-colouring admits an infinite
red matching. The distinct colours also separate the two ranges. -/
theorem infiniteFourPairMatching (k : X → Fin 4)
    (p : ∀ x y, Red (M.L x y) → k x ≠ k y) (i j : Fin 4) (ij : i ≠ j) :
    ∃ x y : ℕ → X, Function.Injective x ∧ Function.Injective y ∧
      ∀ n, k (x n) = i ∧ k (y n) = j ∧ Red (M.L (x n) (y n)) := by
  obtain ⟨F,d,hit⟩ := disjointFour M
  obtain ⟨x,y,a,b,h⟩ := pairMatching M F d hit k (fun _ x _ y _ ↦ p x y) i j ij
  exact ⟨x,y,a,b,fun n ↦ (h n).2.2⟩

/-- One finite sample forces a matching of size n for every colour pair,
simultaneously for all proper four-colourings of that sample. -/
theorem finiteFourPairMatching (n : ℕ) :
    ∃ G : Finset X, ∀ k : X → Fin 4,
      (∀ x ∈ G, ∀ y ∈ G, Red (M.L x y) → k x ≠ k y) →
      ∀ i j, i ≠ j → ∃ x y : Fin n → X, Function.Injective x ∧ Function.Injective y ∧
        ∀ t, x t ∈ G ∧ y t ∈ G ∧ k (x t) = i ∧ k (y t) = j ∧ Red (M.L (x t) (y t)) := by
  classical
  obtain ⟨F,d,hit⟩ := disjointFour M
  have sub (t : Fin n) : F t ⊆ (Finset.range n).biUnion F :=
    fun _ h ↦ Finset.mem_biUnion.mpr ⟨t,Finset.mem_range.mpr t.isLt,h⟩
  refine ⟨(Finset.range n).biUnion F,fun k p i j ij ↦ ?_⟩
  obtain ⟨x,y,a,b,h⟩ := pairMatching M (fun t : Fin n ↦ F t)
    (fun _ _ ne ↦ d (mt Fin.ext ne)) (fun t ↦ hit t) k
    (fun t x m y r ↦ p x (sub t m) y (sub t r)) i j ij
  exact ⟨x,y,a,b,fun t ↦ ⟨sub t (h t).1,sub t (h t).2.1,(h t).2.2⟩⟩

omit [Nonempty X] in
/-- Catalog form of the obstruction after any prescribed number of deletions. -/
theorem catalogEveryRobustFour {N : AtomicNetwork ra79 X} (sat : N.Saturated)
    (root : X) (n : ℕ) :
    let R := sound.repOfNetwork sat
    ∃ G : Finset X, ∀ E : Finset X, E.card ≤ n → ∀ k : X → Fin 3,
      ∃ x ∈ G, ∃ y ∈ G, x ∉ E ∧ y ∉ E ∧ Red (R.L x y) ∧ k x = k y := by
  have : Nonempty X := ⟨root⟩
  exact everyRobustFour _ n

omit [Nonempty X] in
/-- Every pair in every proper four-colouring supports an infinite matching. -/
theorem catalogInfiniteFourPairMatching {N : AtomicNetwork ra79 X} (sat : N.Saturated)
    (root : X) (k : X → Fin 4) :
    let R := sound.repOfNetwork sat
    (∀ x y, Red (R.L x y) → k x ≠ k y) → ∀ i j, i ≠ j →
    ∃ x y : ℕ → X, Function.Injective x ∧ Function.Injective y ∧
      ∀ n, k (x n) = i ∧ k (y n) = j ∧ Red (R.L (x n) (y n)) := by
  have : Nonempty X := ⟨root⟩
  exact infiniteFourPairMatching _ k

end RACatalog.S0N2.RA79
