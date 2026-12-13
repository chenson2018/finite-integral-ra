/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module
public import Solution.Theory.RA79.ChainUniformity
public import Solution.Theory.RA79.ForkUniformity

/-!
# Blue chains alone obstruct homogeneity in 79₈₃

Blue chains alone and signed red forks alone each fail uniform extension.
-/

@[expose] public section

namespace RACatalog.S0N2.RA79
open Cslib.RelationAlgebra Deletion

variable {X : Type*} (M : code.Rep X)

theorem noTriangleTransfer [Nonempty X] (_fork : Transfers M 1 1 3)
    (chain : Transfers M 3 3 3) : False := noChainTransfer M chain

/-- Two increasing blue triples cannot be matched by any label-preserving
self-map in one of the two directions. -/
theorem catalogDistinctChains [Nonempty X] {N : AtomicNetwork ra79 X} (sat : N.Saturated) :
    let R := sound.repOfNetwork sat
    ∃ x y z u v w : X, R.L x y = 3 ∧ R.L x z = 3 ∧ R.L y z = 3 ∧
      R.L u v = 3 ∧ R.L u w = 3 ∧ R.L v w = 3 ∧
      ¬ ∃ f : X → X, f u = x ∧ f v = y ∧ f w = z ∧
        ∀ i j, R.L (f i) (f j) = R.L i j := by
  classical
  intro R
  by_contra none
  apply noChainTransfer R
  intro x y z u v w p a b c d e g
  have move : ∃ f : X → X, f u = x ∧ f v = y ∧ f w = z ∧
      ∀ i j, R.L (f i) (f j) = R.L i j :=
    by_contra fun n ↦ none ⟨x,y,z,u,v,w,a,b,c,d,e,g,n⟩
  obtain ⟨f,hx,hy,hz,h⟩ := move
  exact ⟨f p,by rw [← hx,h],by rw [← hy,h],by rw [← hz,h]⟩

/-- Even on two ordered label patterns, label-preserving maps cannot
move every triangle to every other copy. This applies to automorphisms. -/
theorem catalogNoTriangleHomogeneity [Nonempty X] {N : AtomicNetwork ra79 X}
    (sat : N.Saturated) :
    let R := sound.repOfNetwork sat
    ¬ ∀ x y z u v w : X, (R.L x y = 1 ∨ R.L x y = 3) →
      R.L x z = R.L x y → R.L y z = 3 →
      R.L u v = R.L x y → R.L u w = R.L x z → R.L v w = R.L y z →
      ∃ f : X → X, f u = x ∧ f v = y ∧ f w = z ∧
        ∀ i j, R.L (f i) (f j) = R.L i j := by
  intro R move
  have transfer (a : ℕ) (ok : a = 1 ∨ a = 3) : Transfers R a a 3 := by
    intro x y z u v w p xy xz yz uv uw vw
    obtain ⟨f,hx,hy,hz,h⟩ := move x y z u v w (by rwa [xy]) (xz.trans xy.symm) yz
      (uv.trans xy.symm) (uw.trans xz.symm) (vw.trans yz.symm)
    exact ⟨f p,by rw [← hx,h],by rw [← hy,h],by rw [← hz,h]⟩
  exact noChainTransfer R (transfer 3 (.inr rfl))

end RACatalog.S0N2.RA79
