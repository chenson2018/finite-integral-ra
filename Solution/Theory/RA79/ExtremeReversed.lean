/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Solution.Theory.RA79.ExtremeDirections

/-! # Reversed half-graphs with an extreme side -/

@[expose] public section
namespace RACatalog.S0N2.RA79
open Cslib.RelationAlgebra Deletion PageCover
variable {X : Type*}

/-- With mixed chains excluded, both internal directions agree with the
extreme direction, and all late cross labels point the other way. -/
theorem forcedExtremeReversed [Nonempty X] (M : code.Rep X) (nr : ¬ RootInExtension M)
    (nm : ¬ MixedHalf M) :
    ∃ A B b, Blue b ∧ ∀ extra : Finset X → Finset X, (∀ F, F ⊆ extra F) →
    ∃ (x y : ℕ → X) (a : ℕ) (F G : ℕ → Finset X),
      OrderedHalfGraph M x y a (7 - b) b b ∧
      (∀ i j, i < j → (x i ∈ F j ∧ y i ∈ F j) ∧ x i ∈ G j ∧ y i ∈ G j) ∧
      (∀ i, Tracks M A B extra (F i) (x i) ∧ Tracks M B (fun z ↦ ¬ A z) extra (G i) (y i)) ∧
      ((∀ i, ExtremeOver M b extra (F i) (x i)) ∨
       (∀ i, ExtremeOver M b extra (G i) (y i))) := by
  obtain ⟨A,B,b,k,h⟩ := forcedDirectedAsymmetry M nr
  refine ⟨A,B,b,k,fun extra keep ↦ ?_⟩
  obtain ⟨x,y,a,l,c,d,F,G,o,t,m,u,v⟩ := h.realize extra keep
  have cd : c = d := by_contra fun ne ↦ nm ⟨x,y,a,l,c,d,o,ne⟩
  subst d
  have cb : c = b := v.elim And.left And.left
  subst c
  have := o.blue
  have lb : l = 7 - b := by omega
  subst l
  exact ⟨x,y,a,F,G,o,m,u,v.imp (fun p ↦ p.2.2) And.right⟩

theorem catalogExtremeReversed {N : AtomicNetwork ra79 X} (sat : N.Saturated) (root : X) :
    let R := sound.repOfNetwork sat
    RootInExtension R ∨ MixedHalf R ∨
    ∃ A B b, Blue b ∧ ∀ extra : Finset X → Finset X, (∀ F, F ⊆ extra F) →
    ∃ (x y : ℕ → X) (a : ℕ) (F G : ℕ → Finset X),
      OrderedHalfGraph R x y a (7 - b) b b ∧
      (∀ i j, i < j → (x i ∈ F j ∧ y i ∈ F j) ∧ x i ∈ G j ∧ y i ∈ G j) ∧
      (∀ i, Tracks R A B extra (F i) (x i) ∧ Tracks R B (fun z ↦ ¬ A z) extra (G i) (y i)) ∧
      ((∀ i, ExtremeOver R b extra (F i) (x i)) ∨
       (∀ i, ExtremeOver R b extra (G i) (y i))) := by
  let : Nonempty X := ⟨root⟩
  exact or_iff_not_imp_left.mpr fun nr ↦ or_iff_not_imp_left.mpr (forcedExtremeReversed _ nr)

end RACatalog.S0N2.RA79
