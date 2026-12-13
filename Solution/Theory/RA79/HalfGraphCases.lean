/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Solution.Theory.RA79.AlignedMixedEdge
public import Solution.Theory.RA79.MixedHalfGraph

/-! # Alternatives for the directions on the forced half-graph -/

@[expose] public section
namespace RACatalog.S0N2.RA79
open Cslib.RelationAlgebra Deletion PageCover PageCover.Vertex
variable {X : Type*} {M : code.Rep X}

/-- The strict half-graphs go around the three chains. Each blue
cross label agrees with the common direction within the chains. -/
def HalfGraphRing (M : code.Rep X) :=
  ∃ (x y z : ℕ → X) (a b c d : ℕ), OrderedHalfGraph M x y a b b b ∧
    (∀ i, M.L (y i) (z i) = b ∧ M.L (z i) (x i) = b) ∧
    (∀ i j, i < j → M.L (z i) (z j) = b) ∧ StrictHalf M y z c b ∧ StrictHalf M z x d b

private theorem StrictHalf.align {x y : ℕ → X} {a b c d : ℕ} (h : StrictHalf M x y a b)
    (all : AllAligned M) (k : Blue c) (l : Blue d)
    (u : ∀ i j, i < j → M.L (x i) (x j) = c)
    (v : ∀ i j, i < j → M.L (y i) (y j) = d) : c = b ∧ d = b :=
  all (show OrderedHalfGraph M (fun i ↦ x (2*i+1)) (fun i ↦ y (2*i+2)) a b c d from
    ⟨h.red,h.blue,k,l,fun _ _ lt ↦ ⟨u _ _ (by omega),v _ _ (by omega)⟩,
      h.extract.early,h.extract.late⟩)

theorem AllAligned.ringOrRoot [Nonempty X] (all : AllAligned M) :
    AnchoredHalf M ∨ HalfGraphRing M := by
  refine or_iff_not_imp_left.mpr fun no ↦ ?_
  obtain ⟨x,y,a,b,h⟩ := forcedHalfGraph M
  obtain ⟨c,k,u⟩ := h.left
  obtain ⟨d,l,v⟩ := h.right
  have o : OrderedHalfGraph M x y a b c d :=
    ⟨h.red,h.blue,k,l,fun _ _ lt ↦ ⟨u _ _ lt,v _ _ lt⟩,h.early,h.late⟩
  obtain ⟨s,t⟩ := all o
  subst c d
  obtain ⟨g,z,p,q,r,s,_,xy,m,yz,zx⟩ := o.ring no
  obtain ⟨e,j,w⟩ := yz.right
  obtain ⟨bq,eq⟩ := yz.align all k j (fun _ _ lt ↦ (xy.chains _ _ lt).2) w
  have bs := (zx.align all j k w (fun _ _ lt ↦ (xy.chains _ _ lt).1)).2
  subst q s e
  exact ⟨_,_,_,_,_,_,_,xy,m,w,yz,zx⟩

/-- A mixed pair of ends with the extreme samples and their sign
retained. The first named end is the centre. -/
def CentredEndReturn (M : code.Rep X) :=
  ∃ (A B C : Vertex M) (b d : ℕ), EndReturn A B C b d ∧ Mid A B C b ∧ Interpolates A B C b

theorem centreOfAgreement [Nonempty X] (all : EndAgreement M) : CentredEndReturn M := by
  obtain ⟨A,B,a,b,ab⟩ := alignedMixedEdge all
  obtain ⟨C,d,m,h⟩ := ab.chooseCentre all.reflect (.inl rfl : Blue 3) a b
  rcases h with v|v
  · exact ⟨A,B,C,3,d,m,v,m.interpolates⟩
  exact ⟨B,A,C,4,3 - d,m.reverse,v,m.reverse.interpolates⟩

theorem AllAligned.centre [Nonempty X] (all : AllAligned M) : CentredEndReturn M :=
  centreOfAgreement (agreementOfAlignment all)

/-- Either some chain runs against the blue cross edges, or there
are simultaneous constraints on the half-graphs and the end limits. -/
theorem catalogHalfGraphCases {N : AtomicNetwork ra79 X} (sat : N.Saturated) (root : X) :
    let R := sound.repOfNetwork sat
    (∃ (x y : ℕ → X) (a b c d : ℕ), OrderedHalfGraph R x y a b c d ∧
      (c ≠ b ∨ d ≠ b)) ∨
    (AllAligned R ∧ CentredEndReturn R ∧ (AnchoredHalf R ∨ HalfGraphRing R)) := by
  let : Nonempty X := ⟨root⟩
  dsimp only
  by_cases h : AllAligned (sound.repOfNetwork sat)
  · exact .inr ⟨h,h.centre,h.ringOrRoot⟩
  unfold AllAligned at h
  push Not at h
  obtain ⟨x,y,a,b,c,d,o,u⟩ := h
  exact .inl ⟨x,y,a,b,c,d,o,by tauto⟩

end RACatalog.S0N2.RA79
