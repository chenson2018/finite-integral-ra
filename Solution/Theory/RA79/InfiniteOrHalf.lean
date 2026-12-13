/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import Solution.Theory.RA79.NoNestLeaves

/-!
# An infinite directed complete tripartite graph or a half-graph in 79₈₃

Suppose there is no nesting. Place almost all of one wall below a
second cut and above a third. Their upper classes meet finitely since
arbitrarily high points of the first wall see the second upper class
in red. In the absence of a half-graph the second and third walls
have common points. This forces infinitely many points in a further
intersection that has to be finite by the absence of nesting.
-/

@[expose] public section

namespace RACatalog.S0N2.RA79
open Cslib.RelationAlgebra

variable {X : Type*} {M : code.Rep X}

namespace Frame

variable (P Q S : Frame M) (n : ¬ Nested M)

include n in
theorem highAtSharedWall (small : Set.Finite {x | P.forward.H x ∧ Q.forward.H x})
    {x} (p : P.W x) (q : Q.W x) :
    Set.Infinite {y | P.forward.H y ∧ Q.W y} := by
  have fin : Set.Finite {x | (BlueDual.reflect P).forward.L x ∧
      (BlueDual.reflect Q).forward.L x} :=
    small.subset fun y h ↦ ⟨(BlueDual.low P y).mp h.1,(BlueDual.low Q y).mp h.2⟩
  apply ((BlueDual.reflect P).sharedForcesLow (BlueDual.reflect Q) fin
    ((BlueDual.reflect Q).lowAvailableOfNoNested (mt (BlueDual.nested M).mp n))
    (x := x) p q).mono
  intro y h
  exact ⟨(BlueDual.low P y).mp h.1,h.2⟩

include n in
theorem upperMeetFinite [Nonempty X] (below : P.BelowAlmost Q)
    {E : Finset X} (above : ∀ x, P.W x → x ∉ E → S.forward.H x) :
    Set.Finite {x | S.forward.H x ∧ Q.forward.H x} := by
  classical
  obtain ⟨D,d⟩ := below.exceptions
  obtain ⟨_,_,get⟩ := P.highLeavesOfNoNested n
  apply overlap M n (S.colourRich (.inr rfl))
  intro F
  obtain ⟨h,w,_,hi⟩ := get (D ∪ E ∪ F)
  have out : h ∉ D ∪ E ∪ F := by
    intro m
    have := hi h m
    rw [M.L_self] at this
    unfold Red at this
    omega
  have l := d h w fun m ↦ out (by simp [m])
  exact ⟨h,fun m ↦ out (by simp [m]),above h w (fun m ↦ out (by simp [m])),
    fun x m u ↦ (hi x (by simp [m])).resolve_right (Q.forward.cut x h u l)⟩

include n in
theorem noForwardFrame [Nonempty X] (none : ∀ x y a b, ¬ HalfGraph M x y a b)
    (b : P.b = 3) : False := by
  classical
  obtain ⟨Q,r⟩ := P.belowWallOfNoNested n
  obtain ⟨_,g⟩ := P.highLeavesOfNoNested n
  have eq := (r.orientation none g).trans b.symm
  obtain ⟨S,f,E,e⟩ := P.aboveWallOfNoNested n
  have far : P.Far Q := r.ww
  have o := (Q.finiteWallIff P none n eq).mp far.symm
  have often : Q.Often S.forward.H := by
    intro F
    obtain ⟨x,l,w,t⟩ := o (E ∪ F)
    have out : x ∉ E := by
      intro m
      have := (t x (Finset.mem_union_left _ m)).trans (Q.fl _ l)
      rw [M.L_self] at this
      have := Q.blue
      omega
    exact ⟨x,l,e x w out,fun y m ↦ t y (Finset.mem_union_right _ m)⟩
  obtain ⟨x,q,s⟩ := (((P.threeWalls Q S none).resolve_left fun h ↦ h far).resolve_left
    fun h ↦ h f).nonempty
  apply S.highAtSharedWall Q n (P.upperMeetFinite Q S n r e) s q
  exact overlap M n (S.colourRich (.inr rfl)) (Q.oftenRich often)

end Frame

/-- Absence of a half-graph forces nesting. -/
theorem nestedOfNoHalf [Nonempty X] (none : ∀ x y a b, ¬ HalfGraph M x y a b) :
    Nested M := by
  classical
  by_contra n
  obtain ⟨P,_⟩ := avoidSign M (Classical.arbitrary X) (.inl rfl)
  obtain ⟨Q,r⟩ := P.belowWallOfNoNested n
  obtain ⟨_,h⟩ := P.highLeavesOfNoNested n
  exact Q.noForwardFrame n none (r.orientation none h)

/-- All three infinite parts can be fixed simultaneously. -/
theorem trianglesOfNoHalf [Nonempty X] (none : ∀ x y a b, ¬ HalfGraph M x y a b) :
    InfiniteTriangles M :=
  (nestedIffTriangles M none).mp (nestedOfNoHalf none)

/-- Either the red relation contains an infinite half-graph, or three
infinite blue chains have all red arrows cycling between the parts. -/
theorem catalogInfiniteOrHalf {N : AtomicNetwork ra79 X} (sat : N.Saturated) (root : X) :
    let R := sound.repOfNetwork sat
    InfiniteTriangles R ∨ ∃ x y a b, HalfGraph R x y a b := by
  have : Nonempty X := ⟨root⟩
  apply or_iff_not_imp_right.mpr
  push Not
  exact trianglesOfNoHalf

end RACatalog.S0N2.RA79
