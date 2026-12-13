/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import Solution.Theory.RA79.NoNestLeaves
import Mathlib.Data.Fintype.Pigeonhole

/-!
# The relative positions of three walls

If almost all of one wall lies below a second cut and above a third,
a pair of points on the first wall determines the order of the two
other walls. No restriction on half-graphs is needed.
-/

@[expose] public section

namespace RACatalog.S0N2.RA79

open Cslib.RelationAlgebra

variable {X : Type*} {M : code.Rep X}

/-- Containment up to finitely many exceptions. -/
def AlmostIn (A B : X → Prop) := Set.Finite {x | A x ∧ ¬ B x}

namespace Frame

variable (P Q S : Frame M) (n : ¬ Nested M)

include n in
theorem wallSupply [Nonempty X] :
    ∃ E : Finset X, RichIn M (fun x ↦ P.W x ∧ x ∉ E) P.forward.L := by
  obtain ⟨_,r⟩ := P.belowWallOfNoNested n
  obtain ⟨E,e⟩ := r.exceptions
  refine ⟨E,fun F ↦ ?_⟩
  obtain ⟨l,ll,a,lo⟩ := r.supply F
  refine ⟨l,?_,ll,fun x m t ↦ a x m (e x t.1 t.2)⟩
  intro m
  have := lo l m
  rw [M.L_self] at this
  unfold Red at this
  omega

include n in
theorem wallSupplyHigh [Nonempty X] :
    ∃ E : Finset X, RichIn M (fun x ↦ P.W x ∧ x ∉ E) P.forward.H := by
  obtain ⟨E,t⟩ := (BlueDual.reflect P).wallSupply (mt (BlueDual.nested M).mp n)
  refine ⟨E,fun F ↦ ?_⟩
  obtain ⟨h,o,hh,r⟩ := t F
  exact ⟨h,o,(BlueDual.low P h).mp hh,fun x m w ↦ (BlueDual.red _).mp (r x m w)⟩

include n in
private theorem sideOfSupply {A : X → Prop} {E : Finset X}
    (s : RichIn M (fun x ↦ Q.W x ∧ x ∉ E) A)
    (small : Set.Finite {x | A x ∧ P.W x}) (far : P.Far Q) :
    AlmostIn Q.W P.forward.L ∨ AlmostIn Q.W P.forward.H := by
  have no (B : X → Prop) (r : Rich M B)
      (t : RichIn M (fun x ↦ Q.W x ∧ x ∉ E) (fun x ↦ A x ∧ B x)) :
      Set.Finite {x | B x ∧ Q.W x} := by
    have a := overlap M n r (t.avoid (C := B)
      (Set.finite_empty.subset (fun _ e ↦ e.2 e.1.2)))
    apply (a.union E.finite_toSet).subset
    rintro x ⟨b,w⟩
    exact or_iff_not_imp_right.mpr fun o ↦ ⟨b,w,o⟩
  have m : Set.Finite {x | A x ∧ ¬ (P.forward.L x ∨ P.forward.H x)} :=
    small.subset fun x h ↦ ⟨h.1,((P.forward.cover x).resolve_left
      (fun l ↦ h.2 (.inl l))).resolve_left (fun u ↦ h.2 (.inr u))⟩
  rcases s.split m with l|h
  · right
    apply ((no _ (P.colourRich (.inl rfl)) l).union far).subset
    rintro x ⟨w,t⟩
    rcases P.forward.cover x with a|a|a
    · exact .inl ⟨a,w⟩
    · exact (t a).elim
    exact .inr ⟨a,w⟩
  left
  apply ((no _ (P.colourRich (.inr rfl)) h).union far).subset
  rintro x ⟨w,t⟩
  exact ((P.forward.cover x).resolve_left t).imp (fun u ↦ ⟨u,w⟩) (fun u ↦ ⟨u,w⟩)

include n in
theorem otherSide [Nonempty X] (a : AlmostIn P.W Q.forward.L ∨ AlmostIn P.W Q.forward.H) :
    AlmostIn Q.W P.forward.L ∨ AlmostIn Q.W P.forward.H := by
  rcases a with a|a
  · obtain ⟨_,t⟩ := Q.wallSupplyHigh n
    apply P.sideOfSupply Q n t
    · exact a.subset fun x h ↦ ⟨h.2,fun l ↦ by
        have u : Q.f x = 4 := h.1
        exact (show (4:ℕ) ≠ 3 by decide) (u.symm.trans l)⟩
    exact a.subset fun x h ↦ ⟨h.1,fun l ↦ by
      have u := Q.fw x h.2
      change Q.f x = 3 at l
      unfold Red at u
      omega⟩
  obtain ⟨_,t⟩ := Q.wallSupply n
  apply P.sideOfSupply Q n t
  · exact a.subset fun x h ↦ ⟨h.2,fun l ↦ by
      have u : Q.f x = 3 := h.1
      exact (show (3:ℕ) ≠ 4 by decide) (u.symm.trans l)⟩
  exact a.subset fun x h ↦ ⟨h.1,fun l ↦ by
    have u := Q.fw x h.2
    change Q.f x = 4 at l
    unfold Red at u
    omega⟩

variable (many : (Centres M P.W).Infinite)
    (lo : AlmostIn P.W Q.forward.L) (hi : AlmostIn P.W S.forward.H)

/-- At an endpoint of an edge common to the two classes, the same
sign is missing into both. -/
def MissingBoth (Q S : Frame M) (x : X) (d : ℕ) :=
  ∀ z, M.L x z = d → ¬ Q.forward.L z ∧ ¬ S.forward.H z

include many lo hi in
private theorem twins (F : Finset X) :
    ∃ x y d, x ≠ y ∧ x ∈ Centres M P.W ∧ Q.forward.L x ∧ S.forward.H x ∧ Q.forward.L y ∧
      S.forward.H y ∧
      Red d ∧ MissingBoth Q S x d ∧ MissingBoth Q S y d ∧
      ∀ z ∈ F, M.L x z = M.L y z := by
  classical
  let T := {x | x ∈ Centres M P.W ∧ Q.forward.L x ∧ S.forward.H x}
  have inf : T.Infinite := by
    intro fin
    apply many
    apply (fin.union (lo.union hi)).subset
    intro x m
    by_cases l : Q.forward.L x
    · by_cases h : S.forward.H x
      · exact .inl ⟨m,l,h⟩
      exact .inr (.inr ⟨m.1,h⟩)
    exact .inr (.inl ⟨m.1,l⟩)
  have pick (x : T) : ∃ d, Red d ∧ MissingBoth Q S x.val d := by
    have i : Set.Infinite {y | P.W y ∧ Red (M.L x.val y)} := x.property.1.2
    obtain ⟨y,⟨w,r⟩,out⟩ := i.exists_notMem_finset (lo.union hi).toFinset
    have ly : Q.forward.L y := by
      by_contra g
      exact out ((lo.union hi).mem_toFinset.mpr (.inl ⟨w,g⟩))
    have hy : S.forward.H y := by
      by_contra g
      exact out ((lo.union hi).mem_toFinset.mpr (.inr ⟨w,g⟩))
    obtain ⟨d,a,b⟩ := Q.forward.low x.val x.property.2.1
    obtain ⟨e,c,m⟩ := S.forward.high x.val x.property.2.2
    have eq : e = d := by
      have := b y ly
      have := m y hy
      unfold Red at *
      omega
    subst e
    exact ⟨d,a,fun z k ↦ ⟨fun l ↦ b z l k,fun h ↦ m z h k⟩⟩
  choose d r miss using pick
  have : Infinite T := Set.infinite_coe_iff.mpr inf
  let f (x : T) : Fin 5 × (↥F → Fin 5) :=
    (⟨d x,by have := r x; unfold Red at this; omega⟩,fun z ↦ ⟨_,M.lt x.val z.val⟩)
  obtain ⟨x,y,ne,eq⟩ := Finite.exists_ne_map_eq_of_infinite f
  have same : d x = d y := congrArg (fun z ↦ z.1.val) eq
  exact ⟨x.val,y.val,d x,fun e ↦ ne (Subtype.ext e),x.property.1,x.property.2.1,x.property.2.2,
    y.property.2.1,y.property.2.2,r x,miss x,same.symm ▸ miss y,
    fun z m ↦ congrArg (fun g ↦ (g.2 ⟨z,m⟩).val) eq⟩

include many lo hi in
theorem acrossWalls (F : Finset X) :
    ∃ u v, Q.W u ∧ S.W v ∧ u ∉ F ∧ v ∉ F ∧ M.L u v = 3 := by
  obtain ⟨x,y,d,ne,_,_,_,l,h,r,m,_,agree⟩ := P.twins Q S many lo hi F
  obtain ⟨u,xu,yu⟩ := bracket M r (.inr rfl) ne
  obtain ⟨v,xv,yv⟩ := bracket M r (.inl rfl) ne
  have uy := flip M (.inr rfl) yu
  refine ⟨u,v,((Q.forward.cover u).resolve_left (m _ xu).1).resolve_left
    (fun z ↦ Q.forward.cut _ _ z l uy),
    ((S.forward.cover v).resolve_left (fun z ↦ S.forward.cut _ _ h z yv)).resolve_left
      (m _ xv).2,?_,?_,step M (.inl rfl) uy yv (comparable M r xu xv)⟩
  · intro e
    have := agree u e
    unfold Red at r
    omega
  intro e
  have := agree v e
  unfold Red at r
  omega

include many lo hi in
/-- The two walls together cannot lie almost entirely inside one block. -/
theorem noJointBlock {B : X → Prop} (block : Block M B)
    (q : AlmostIn Q.W B) (s : AlmostIn S.W B) : False := by
  classical
  obtain ⟨x,y,d,ne,cx,l,h,ly,_,r,m,k,agree⟩ := P.twins Q S many lo hi (q.union s).toFinset
  obtain ⟨u,xu,yu⟩ := bracket M r (.inr rfl) ne
  have w := ((Q.forward.cover u).resolve_left (m _ xu).1).resolve_left
    (fun z ↦ Q.forward.cut _ _ z ly (flip M (.inr rfl) yu))
  have bu : B u := by
    by_contra o
    have := agree u ((q.union s).mem_toFinset.mpr (.inl ⟨w,o⟩))
    unfold Red at r
    omega
  obtain ⟨v,yv,out,uv⟩ := outsideBlock M block bu (.inr yu) r
  have diff : M.L x v ≠ d := fun e ↦ comparable M r xu e uv
  have good : v ∉ (q.union s).toFinset := fun e ↦ diff ((agree v e).trans yv)
  have qv := ((Q.forward.cover v).resolve_left (k v yv).1).resolve_right
    fun t ↦ good ((q.union s).mem_toFinset.mpr (.inl ⟨t,out⟩))
  have sv := ((S.forward.cover v).resolve_right
    fun t ↦ t.elim (k v yv).2 (fun t ↦ good ((q.union s).mem_toFinset.mpr (.inr ⟨t,out⟩))))
  have xv : Red (M.L x v) := by
    have nz : M.L x v ≠ 0 := fun e ↦ (k _ yv).1 ((M.eq_zero_iff _ _).mp e ▸ l)
    have n3 := S.forward.cut _ _ h sv
    have n4 : M.L x v ≠ 4 := fun e ↦ Q.forward.cut _ _ qv l (flip M (.inr rfl) e)
    have t : M.L x v < 5 := M.lt _ _
    unfold Red
    omega
  -- A second contact in the opposite cell must see x with its missing
  -- sign, because it sees every neighbour of x in the intersection.
  have i : Set.Infinite {z | P.W z ∧ Red (M.L x z)} := cx.2
  obtain ⟨z,⟨wz,xz⟩,o⟩ := i.exists_notMem_finset (lo.union hi).toFinset
  have lz : Q.forward.L z := by
    by_contra t
    exact o ((lo.union hi).mem_toFinset.mpr (.inl ⟨wz,t⟩))
  have hz : S.forward.H z := by
    by_contra t
    exact o ((lo.union hi).mem_toFinset.mpr (.inr ⟨wz,t⟩))
  have zv : Red (M.L z v) := by
    have nz : M.L z v ≠ 0 := fun e ↦ (k _ yv).1 ((M.eq_zero_iff _ _).mp e ▸ lz)
    have n3 := S.forward.cut _ _ hz sv
    have n4 : M.L z v ≠ 4 := fun e ↦ Q.forward.cut _ _ qv lz (flip M (.inr rfl) e)
    have t : M.L z v < 5 := M.lt _ _
    unfold Red
    omega
  have e : M.L x z ≠ d := fun j ↦ (m z j).1 lz
  exact comparable M xv rfl (show M.L x z = M.L x v by unfold Red at *; omega)
    (reverseRed M zv)

include n many lo hi in
theorem orderedWalls [Nonempty X] :
    AlmostIn Q.W P.forward.L ∧ AlmostIn S.W P.forward.H := by
  classical
  rcases P.otherSide Q n (.inl lo) with a|a <;>
    rcases P.otherSide S n (.inr hi) with b|b
  · exact (P.noJointBlock Q S many lo hi P.forward.low a b).elim
  · exact ⟨a,b⟩
  · obtain ⟨u,v,q,s,g,k,e⟩ := P.acrossWalls Q S many lo hi (a.union b).toFinset
    have h : P.forward.H u := by
      by_contra t
      exact g ((a.union b).mem_toFinset.mpr (.inl ⟨q,t⟩))
    have l : P.forward.L v := by
      by_contra t
      exact k ((a.union b).mem_toFinset.mpr (.inr ⟨s,t⟩))
    exact (P.forward.cut _ _ h l e).elim
  exact (P.noJointBlock Q S many lo hi P.forward.high a b).elim

end Frame
end RACatalog.S0N2.RA79
