/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Solution.Theory.RA79.TwoEnds
public import Solution.Theory.RA79.NeighbourPaths

/-!
# A uniform bound on all finite directed distances after deleting a block

The alternative on three points transfers from an ultraproduct with
a uniform bound. Along any path, locate the first step for which the
alternative changes. This bounds the length needed for the entire path.
-/

@[expose] public section
namespace RACatalog.S0N2.RA79
open Filter Deletion Cslib.RelationAlgebra
universe u

def Within {X : Type*} (M : code.Rep X) (A : X → Prop) (n : ℕ) (x y : X) :=
  ∃ l ≤ n, OutsideWalk M A 3 x l y

namespace Deletion.Product
variable {X : ℕ → Type u} (M : ∀ n, code.Rep (X n)) (A : ∀ n, X n → Prop)
    {x y : ∀ n, X n}

theorem avoid (h : ∀ i, ¬ A i (x i)) : ¬ part A (put x) := by
  intro v
  obtain ⟨i,g,t⟩ := ((out x).and v).exists
  exact h i (g ▸ t)

theorem within (p : OutsidePath (network M) (part A) 3 (put x) (put y)) :
    ∃ i, Within (M i) (A i) i (x i) (y i) := by
  obtain ⟨l,m⟩ := transfer M A p
  have big : ∀ᶠ i in F, l ≤ i := (eventually_ge_atTop l).filter_mono (Ultrafilter.of_le _)
  obtain ⟨i,e,f,w,g⟩ := ((out x).and ((out y).and (big.and m))).exists
  exact ⟨i,l,w,by rwa [e,f] at g⟩

end Deletion.Product

theorem uniformEither :
    ∃ n : ℕ, ∀ (X : Type u) (M : code.Rep X) (A : X → Prop), Block M A →
      ∀ x y z, ¬ A x → ¬ A y → ¬ A z → Within M A n x y ∨ Within M A n y z := by
  classical
  open Deletion.Product in
    by_contra! fail
    choose X M A a x y z u v w bad using fail
    rcases outsideEither (block M A a) (avoid A u) (avoid A v) (avoid A w) with e|e
    · obtain ⟨i,g⟩ := within M A e
      exact (bad i).1 g
    obtain ⟨i,g⟩ := within M A e
    exact (bad i).2 g

variable {X : Type u} {M : code.Rep X} {A : X → Prop} {x y z : X} {n : ℕ}

theorem compressWalk (p : ∀ x y z, ¬ A x → ¬ A y → ¬ A z →
    Within M A n x y ∨ Within M A n y z)
    (u : ¬ A x) (v : ¬ A z) (path : OutsidePath M A 3 x y)
    (last : Within M A n y z) : Within M A (2*n+1) x z := by
  induction path with
  | refl =>
    obtain ⟨l,b,e⟩ := last
    exact ⟨l,by omega,e⟩
  | @tail s t _ edge ih =>
    obtain ⟨os,ot,e⟩ := edge
    rcases p x s z u os v with q|q
    · obtain ⟨k,i,f⟩ := q
      obtain ⟨l,j,g⟩ := last
      exact ⟨k+1+l,by omega,OutsideWalk.append M (f.snoc os ot e) g⟩
    exact ih q

/-- A single constant bounds every finite distance, even between
points in distinct strong components. -/
theorem blockDiameter :
    ∃ n : ℕ, ∀ (X : Type u) (M : code.Rep X) (A : X → Prop), Block M A →
      ∀ x y, ¬ A x → ¬ A y → (OutsidePath M A 3 x y ↔ Within M A n x y) := by
  obtain ⟨n,p⟩ := uniformEither.{u}
  refine ⟨2*n+1,fun X M A a x y u v ↦ ⟨fun e ↦ ?_,?_⟩⟩
  · exact compressWalk (p X M A a) u v e ⟨0,Nat.zero_le _,.nil⟩
  rintro ⟨_,_,w⟩
  exact w.path

theorem catalogBlockDiameter :
    ∃ n : ℕ, ∀ (X : Type u) (N : AtomicNetwork ra79 X) (sat : N.Saturated),
      ∀ A, Block (sound.repOfNetwork sat) A → ∀ x y, ¬ A x → ¬ A y →
        (OutsidePath (sound.repOfNetwork sat) A 3 x y ↔
          Within (sound.repOfNetwork sat) A n x y) := by
  obtain ⟨n,p⟩ := blockDiameter.{u}
  exact ⟨n,fun X _ sat ↦ p X (sound.repOfNetwork sat)⟩

end RACatalog.S0N2.RA79
