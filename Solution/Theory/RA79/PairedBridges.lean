/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Solution.Theory.RA79.Bridge

/-! # Opposite returns sharing an endpoint -/

@[expose] public section
namespace RACatalog.S0N2.RA79.PageCover.Vertex
open Deletion
variable {X : Type*} {M : code.Rep X} {A B C D H : Vertex M} {b d : ℕ}
  (free : ∀ x y c e, ¬ HalfGraph M x y c e)

include free in
/-- Every common neighbour of the endpoints contains pairs of the
prescribed sign realizing the first endpoint. -/
theorem Bridge.common (m : Bridge A B C b d) (ad : A.Adj D) (bd' : B.Adj D) :
    A.Inside D d := by
  classical
  obtain ⟨U,u⟩ := A.property.contactTest free D.property
  obtain ⟨V,v⟩ := B.property.contactTest free D.property
  intro F
  obtain ⟨l,o,h,k,_,_,q,_,_,t⟩ := m.sample (F ∪ U ∪ V)
  have dl := (u l (fun z ↦ o (by simp [z])) (fun x z ↦ (t x (by simp [z])).1)).mpr ad
  have dh := (v h (fun z ↦ k (by simp [z])) (fun x z ↦ (t x (by simp [z])).2.1)).mpr bd'
  exact ⟨l,fun z ↦ o (by simp [z]),⟨dl,h,dh,q⟩,fun x z ↦ (t x (by simp [z])).1⟩

include free in
/-- Opposite signs separate each second endpoint from the other
middle. The two second endpoints are adjacent, as are the middles. -/
theorem Bridge.pair (m : Bridge A B C b d) (n : Bridge A H D b (3 - d)) (r : Red d) :
    B.Adj H ∧ ¬ H.Adj C ∧ ¬ B.Adj D ∧ C.Adj D := by
  classical
  have hc : ¬ H.Adj C := fun h ↦ Inside.opposed free (n.common free m.first.adjacent h)
    (m.second.acrossCover free (rr r) m.cover m.first.adjacent) (rr r)
  have hd : H.Inside D d := by simpa only [rd r] using n.second
  have bd' : ¬ B.Adj D := fun h ↦ Inside.opposed free (m.common free n.first.adjacent h)
    (hd.acrossCover free r n.cover n.first.adjacent) r
  obtain ⟨x,_,o,_⟩ :=
    (observe free (Set.toFinite ({A,B,C} : Set (Vertex M))) H).fromLimit H.property ∅
  have bx := ((m.cover x).resolve_left (fun z ↦ n.miss (((o A (by simp)).mp z).symm free)))
    |>.resolve_right (mt (o C (by simp)).mp hc)
  refine ⟨((o B (by simp)).mp bx).symm free,hc,bd',?_⟩
  obtain ⟨U,u⟩ := observe free (Set.toFinite ({A,D} : Set (Vertex M))) B
  obtain ⟨V,v⟩ := observe free (Set.toFinite ({H,D} : Set (Vertex M))) C
  obtain ⟨_,_,h,k,w,j,_,hw,_,t⟩ := m.sample (U ∪ V)
  have obs := u h (fun z ↦ k (by simp [z])) (fun y z ↦ (t y (by simp [z])).2.1)
  have test := v w (fun z ↦ j (by simp [z])) (fun y z ↦ (t y (by simp [z])).2.2)
  apply (test D (by simp)).mp
  by_contra nw
  exact n.order w h (fun z ↦ hc (((test H (by simp)).mp z).symm free)) nw
    (fun z ↦ m.miss (((obs A (by simp)).mp z).symm free))
    (mt (obs D (by simp)).mp bd') hw

end RACatalog.S0N2.RA79.PageCover.Vertex
