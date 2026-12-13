/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Solution.Theory.RA79.ExtremeCut
public import Solution.Theory.RA79.ExtremeReversed
public import Solution.Theory.RA79.Cones

/-! # Two structural alternatives when both chains have the same direction -/

@[expose] public section
namespace RACatalog.S0N2.RA79
open Cslib.RelationAlgebra Deletion PageCover PageCover.Vertex
variable {X : Type*} {M : code.Rep X} {A B : X → Prop} {b : ℕ}

/-- Above each point of the common upper region there is another
point of that region and a point of the first support. -/
theorem UpperCut.above (p : UpperCut M A B b) (x : From M A B)
    (y : EndFrom M B (fun z ↦ ¬ A z) b) (k : Blue b) {z : X} (h : Upper M A B b z) :
    (∃ w, M.L z w = b ∧ Upper M A B b w) ∧ ∃ w, M.L z w = b ∧ A w := by
  have other {P : X → Prop} (l : Block M P) : ∃ w, M.L z w = b ∧ ¬ P w := by
    by_contra! bad
    apply notBlockAbove M k z
    intro w m
    obtain ⟨d,r,e⟩ := l w (bad w m)
    exact ⟨d,r,fun u v ↦ e u (bad u v)⟩
  obtain ⟨w,m,n⟩ := other x.block
  obtain ⟨v,t,u⟩ := other y.fromSupport.block
  exact ⟨⟨w,m,h.closed k m n⟩,v,t,by_contra fun i ↦ u (p.subset v (h.closed k t i))⟩

/-- Every extreme asymmetry starting at A admits a return in which
A is a leaf and Q can be sampled exclusively in the other leaf C. -/
theorem earlierLeaf (nr : ¬ RootInExtension M) (nm : ¬ MixedHalf M)
    {I : Vertex M} {Q : X → Prop} (k : Blue b)
    (x : EndFrom M I.val Q (7 - b)) (y : From M Q (fun z ↦ ¬ I.val z)) :
    ∃ J C, AcrossEnds I J b ∧ Centred J I C (7 - b) ∧ ReflectsAt M J.val b ∧
      ¬ I.Adj C ∧ ¬ C.Adj I ∧ From M Q (fun z ↦ ¬ I.val z ∧ ¬ J.val z ∧ C.val z) := by
  obtain ⟨J,C,d,m,p⟩ := acrossOfAsymmetry (noOpposite (.inl nm))
    (fun h ↦ nr h.single) k x y
  exact ⟨J,C,p,m.asymmetricLeaf (fun h ↦ nr h.single) nm p x y⟩

def AsymmetricLeaf (M : code.Rep X) :=
  ∃ (I J C : Vertex M) (Q : X → Prop) (b : ℕ), Blue b ∧ EndFrom M I.val Q (7 - b) ∧
    AcrossEnds I J b ∧ Centred J I C (7 - b) ∧ ReflectsAt M J.val b ∧
    ¬ I.Adj C ∧ ¬ C.Adj I ∧ From M Q (fun z ↦ ¬ I.val z ∧ ¬ J.val z ∧ C.val z)

/-- The earlier extreme case and the alternative where every pair
with a later extreme has a common upper region. -/
theorem extremeCases [Nonempty X] (M : code.Rep X) (nr : ¬ RootInExtension M)
    (nm : ¬ MixedHalf M) :
    AsymmetricLeaf M ∨ (LaterExtreme M ∧
      (∀ A b, Blue b → ReflectsAt M A b) ∧
      ∀ A B b, Blue b → From M A B → EndFrom M B (fun z ↦ ¬ A z) b → UpperCut M A B b) := by
  by_cases e : ∃ A b, Blue b ∧ EarlierExtreme M A b
  · obtain ⟨A,b,k,Q,x,y⟩ := e
    let I : Vertex M := ⟨A,x.fromSupport.limit⟩
    have t : EndFrom M I.val Q (7 - (7 - b)) := by rwa [bd k]
    obtain ⟨J,C,p⟩ := earlierLeaf nr nm (br k) t y
    exact .inl ⟨I,J,C,Q,_,br k,t,p⟩
  have no (A b) (k : Blue b) : ¬ EarlierExtreme M A b := fun t ↦ e ⟨A,b,k,t⟩
  refine .inr ⟨forcedLater M nr,?_,fun A B b k x y ↦ upperCut x y k nm nr (no A b k) (no B b k)⟩
  intro A b k Q x
  exact forcesOfNoMiss fun y ↦ no A b k ⟨Q,x,y⟩

theorem catalogExtremeCases {N : AtomicNetwork ra79 X} (sat : N.Saturated) (root : X) :
    let R := sound.repOfNetwork sat
    RootInExtension R ∨ MixedHalf R ∨ AsymmetricLeaf R ∨
      ∃ A B b, Blue b ∧ From R A B ∧ EndFrom R B (fun z ↦ ¬ A z) b ∧ UpperCut R A B b := by
  let : Nonempty X := ⟨root⟩
  intro R
  refine or_iff_not_imp_left.mpr fun nr ↦ or_iff_not_imp_left.mpr fun nm ↦ ?_
  rcases extremeCases R nr nm with p|⟨⟨A,B,b,k,x,y⟩,_,v⟩
  · exact .inl p
  exact .inr ⟨A,B,b,k,x,y,v A B b k x y⟩

end RACatalog.S0N2.RA79
