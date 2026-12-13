/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Solution.Theory.RA79.CrossTable

/-!
# Distinct red neighbourhoods toward a fixed end

The finite table gives only finitely many row sets on a region.
Two points whose rows are comparable by inclusion must be blue
or equal. This last observation uses only the original witness rules.
-/

@[expose] public section
namespace RACatalog.S0N2.RA79.PairSamples
open Filter Deletion
variable {X : Type*} {M : code.Rep X} {b : ℕ}

def farRow (M : code.Rep X) (F : Finset X) (b : ℕ) (x : X) :=
  {y | Extreme M F b y ∧ Red (M.L x y)}

theorem finiteFarRows [Nonempty X] (k : Blue b) (sep : JointSeparation M b) :
    ∃ F : Finset X,
      (farRow M F (7 - b) '' {x | Extreme M F b x}).Finite ∧
      (farRow M F b '' {y | Extreme M F (7 - b) y}).Finite := by
  classical
  obtain ⟨F,U,A,B,C,_,test⟩ := crossTable k sep
  let f (s : Set ↥U) := {y | Extreme M F (7 - b) y ∧ ∃ i ∈ s, y ∈ B i}
  let g (s : Set ↥U) := {x | Extreme M F b x ∧ ∃ i ∈ s, x ∈ A i}
  refine ⟨F,(Set.finite_range f).subset ?_,(Set.finite_range g).subset ?_⟩
  · rintro _ ⟨x,h,rfl⟩
    refine ⟨{i | x ∈ A i},?_⟩
    ext y
    exact and_congr_right fun l ↦ (test x y h l).symm
  rintro _ ⟨y,l,rfl⟩
  refine ⟨{i | y ∈ B i},?_⟩
  ext x
  apply and_congr_right
  intro h
  constructor
  · rintro ⟨i,u,v⟩
    exact reverseRed M ((test x y h l).mpr ⟨i,v,u⟩)
  intro r
  obtain ⟨i,u,v⟩ := (test x y h l).mp (reverseRed M r)
  exact ⟨i,v,u⟩

end RACatalog.S0N2.RA79.PairSamples
