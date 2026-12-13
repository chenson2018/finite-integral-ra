/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Solution.Theory.RA79.ForcedCentre

/-! # A blue square at two successive exceptional anchors -/

@[expose] public section
namespace RACatalog.S0N2.RA79.PageCover

variable {X : Type*} {M : code.Rep X} {P Q R : X → Prop}

theorem Forces.both (p : Forces M P Q) (q : Forces M P R) :
    Forces M P (fun x ↦ Q x ∧ R x) := by
  classical
  obtain ⟨F,f⟩ := p
  obtain ⟨G,g⟩ := q
  exact ⟨F ∪ G,fun x o t ↦ ⟨f x (fun m ↦ o (Finset.mem_union_left _ m))
    (fun y m ↦ t y (Finset.mem_union_left _ m)),g x (fun m ↦ o (Finset.mem_union_right _ m))
    (fun y m ↦ t y (Finset.mem_union_right _ m))⟩⟩

theorem forcesNotOfNotFrom (p : ¬ From M P Q) : Forces M P (fun x ↦ ¬ Q x) := by
  obtain ⟨F,f⟩ := not_forall.mp p
  exact ⟨F,fun x o t h ↦ f ⟨x,o,h,t⟩⟩

namespace Vertex
open Deletion
variable {A B C H T D : Vertex M} {b d : ℕ}
  (free : ∀ x y c e, ¬ HalfGraph M x y c e)

/-- Choose two anchors h,k and a middle y above k, red to h.
The return from y to h closes a blue square. Its last corner t
is red to k, and if t misses A it is red to another good middle. -/
theorem anchorSquare (blue : Blue b) (acc : Accumulation M b A.val B.val C.val)
    (p : Forces M B.val P) (q : Forces M C.val Q) :
    ∃ h k y t, P h ∧ P k ∧ Q y ∧ M.L h k = b ∧ M.L k y = b ∧ M.L y t = b ∧
      M.L t h = b ∧ Red (M.L k t) ∧ (¬ A.val t → ∃ w, Q w ∧ Red (M.L t w)) := by
  classical
  obtain ⟨F,f⟩ := p
  obtain ⟨G,g⟩ := q
  obtain ⟨h,o,_,a,u⟩ := acc.nearby (F ∪ G)
  obtain ⟨k,n,_,l,v⟩ := acc.nearby (insert h (F ∪ G))
  have ph := f h (fun m ↦ o (by simp [m])) (fun z m ↦ (u z (by simp [m])).1)
  have pk := f k (fun m ↦ n (by simp [m])) (fun z m ↦ (v z (by simp [m])).1)
  obtain ⟨r,s,t⟩ := v h (by simp)
  have hk := s.resolve_left (mt r.mpr a.inside.2.2)
  obtain ⟨_,y,out,_,ky,_,e⟩ := l.anchor (insert h G)
  have hy := (e h (by simp)).2.2.mp (t.mp a.inside.2.1)
  have qy := g y (fun m ↦ out (by simp [m]))
    (fun z m ↦ (v z (by simp [m])).2.2.trans (e z (by simp [m])).2.2)
  obtain ⟨z,yz,zh⟩ := middle M blue (reverseRed M hy)
  refine ⟨h,k,y,z,ph,pk,qy,hk,ky,yz,zh,?_,fun az ↦ ?_⟩
  · by_contra miss
    exact tri blue hk (step M blue ky yz miss) zh
  obtain ⟨w,o',e'⟩ := a.anchor.limit (insert z G)
  exact ⟨w,g w (fun m ↦ o' (by simp [m]))
    (fun x m ↦ (u x (by simp [m])).2.2.trans (e' x (by simp [m]))),
    (e' z (by simp)).mp (a.anchor.below blue az zh)⟩

def InternalAt (A : Vertex M) (d : ℕ) (x : X) :=
  A.val x ∧ ∃ t, A.val t ∧ M.L x t = d

theorem InternalAt.sign {x z : X} (c : C.InternalAt d x) (rd : Red d)
    (cz : C.val z) (r : Red (M.L x z)) : M.L x z = d := by
  obtain ⟨cx,t,ct,e⟩ := c
  obtain ⟨k,h,m⟩ := C.property.allFrom.block x cx
  have := m t ct
  have := m z cz
  unfold Red at rd r h
  omega

theorem Inside.hit (i : B.Inside C d) (r : Red d) {z : X} (bz : B.val z) (cz : C.val z) :
    ∃ x, C.val x ∧ M.L x z = d := by
  classical
  obtain ⟨x,_,p,e⟩ := i {z}
  exact ⟨x,p.1,InternalAt.sign (C := C) p r cz (reverseRed M ((e z (by simp)).mp bz))⟩

theorem Inside.conflict (i : B.Inside C d) (j : H.Inside C (3 - d)) (r : Red d) {z : X}
    (bz : B.val z) (hz : H.val z) : ¬ C.val z := by
  intro cz
  obtain ⟨x,cx,e⟩ := i.hit r bz cz
  obtain ⟨y,cy,f⟩ := j.hit (rr r) hz cz
  obtain ⟨k,h,m⟩ := C.property.allFrom.block z cz
  have := m x cx
  have := m y cy
  have := rev r e
  have := rev (rr r) f
  unfold Red at r h
  omega

include free in
theorem Inside.avoid (i : B.Inside C d) (j : H.Inside C (3 - d)) (r : Red d) :
    Forces M C.val (fun w ↦ ∀ t, B.val t → H.val t → ¬ Red (M.L t w)) := by
  classical
  have no : ¬ C.Inside B d := fun e ↦ Inside.opposed free i e r
  have no' : ¬ C.Inside H (3 - d) := fun e ↦ Inside.opposed free j e (rr r)
  obtain ⟨S,s⟩ := observe free (Set.toFinite ({B,H} : Set (Vertex M))) C
  obtain ⟨E,e⟩ := forcesNotOfNotFrom no
  obtain ⟨G,g⟩ := forcesNotOfNotFrom no'
  have bc : B.Adj C := by
    intro L
    obtain ⟨x,o,b,t⟩ := i L
    exact ⟨x,o,b.1,t⟩
  have hc : H.Adj C := by
    intro L
    obtain ⟨x,o,b,t⟩ := j L
    exact ⟨x,o,b.1,t⟩
  refine ⟨S ∪ E ∪ G,fun w o u t bt ht z ↦ ?_⟩
  have h := s w (fun m ↦ o (by simp [m])) (fun y m ↦ u y (by simp [m]))
  have p := e w (fun m ↦ o (by simp [m])) (fun y m ↦ u y (by simp [m]))
  have q := g w (fun m ↦ o (by simp [m])) (fun y m ↦ u y (by simp [m]))
  have y := rev z rfl
  by_cases v : M.L w t = d
  · exact p ⟨(h B (by simp)).mpr (bc.symm free),t,bt,v⟩
  exact q ⟨(h H (by simp)).mpr (hc.symm free),t,ht,by unfold Red at r z; omega⟩

/-- To saturate the intersection, it is enough to control one sign
outside B. A red path of that sign can have no middle. -/
theorem Inside.coversIntersection {x t : X} (i : B.Inside T d) (r : Red d)
    (bx : ¬ B.val x) (tx : T.val x)
    (ext : ∀ p, M.L x p = d → ¬ B.val p → T.val p) (bt : B.val t) (tt : T.val t) :
    M.L x t = d := by
  by_contra n
  obtain ⟨p,g,f⟩ := redPath M r (show x ≠ t from fun e ↦ bx (e.symm ▸ bt)) n
  have tp := ext p g (fun bp ↦ i.role r bp bt tt f)
  obtain ⟨k,h,m⟩ := T.property.allFrom.block p tp
  have := m x tx
  have := m t tt
  have := rev r g
  unfold Red at r h
  omega

variable {L : Vertex M}

include free in
/-- Three covers rule out accumulation at B. The returns at B on
opposite leaves force the last corner into B. The return at H on
the shared leaf A excludes it there. -/
theorem squareContradiction (blue : Blue b)
    (m : Mid B A C (7 - b)) (n : Mid H A T (7 - b)) (v : Mid B L D (7 - b))
    (acc : Accumulation M b A.val B.val C.val)
    (a : Forces M B.val (A.InternalAt 2))
    (c : Forces M B.val (C.InternalAt 1))
    (d' : Forces M B.val (D.InternalAt 2))
    (u : Forces M B.val (T.InternalAt 1))
    (i : H.Inside C 2) : False := by
  classical
  have ba : B.Inside A 2 := a.fromLimit B.property
  have bc : B.Inside C 1 := c.fromLimit B.property
  have bt : B.Inside T 1 := u.fromLimit B.property
  have avoid := Inside.avoid free bc i (.inl rfl)
  obtain ⟨h,k,y,t,⟨ha,hc,ht,_,nb⟩,⟨_,kc,_,kd,_⟩,⟨_,oy⟩,_,_,yt,th,kt,later⟩ :=
    anchorSquare blue acc (a.both (c.both (u.both (d'.both
      (forcesNotOfNotFrom (irreflexive free B)))))) (avoid.both
        (observe free (Set.toFinite ({A,C,L,D} : Set (Vertex M))) C))
  have out : ¬ B.val t := by
    intro b'
    have th' := flip M blue th
    have at' : ¬ A.val t := by
      intro e
      have eq := ba.coversIntersection (.inr rfl) nb ha.1 (fun p g w ↦
        ((m.centre.cover p).resolve_left w).resolve_right (fun cp ↦ by
          have := hc.sign (.inl rfl) cp (.inr g)
          omega)) b' e
      exact rb (.inr eq) (br blue) th'
    have ht' : H.val t := by
      by_contra nh
      have tt := ((n.centre.cover t).resolve_left nh).resolve_left at'
      apply rb (d := M.L h t) _ (br blue) th'
      apply Or.inl
      apply bt.coversIntersection (.inl rfl) nb ht.1 _ b' tt
      intro p g w
      have ap : ¬ A.val p := fun z ↦ by have := ha.sign (.inr rfl) z (.inl g); omega
      have cp := ((m.centre.cover p).resolve_left w).resolve_left ap
      apply ((n.centre.cover p).resolve_left (show ¬ H.val p from ?_)).resolve_left ap
      · intro hp
        obtain ⟨x,cx,e⟩ := i.hit (.inr rfl) hp cp
        obtain ⟨s,j,f⟩ := C.property.allFrom.block p cp
        have := f h hc.1
        have := f x cx
        have := rev (.inl rfl) g
        have := rev (.inr rfl) e
        unfold Red at j
        omega
    obtain ⟨w,⟨ww,_⟩,tw⟩ := later at'
    exact ww t b' ht' tw
  have side {P R : Vertex M} (p : Mid B P R (7 - b)) (py : ¬ P.val y) (ry : ¬ R.val y) :
      R.val t := by
    by_contra rt
    exact p.order y t py ry out rt (flip M blue yt)
  have ct := side m (mt (oy A (by simp)).mp (m.disjoint free m).1)
    (mt (oy C (by simp)).mp (irreflexive free C))
  have dt := side v (mt (oy L (by simp)).mp (m.disjoint free v).1)
    (mt (oy D (by simp)).mp (m.disjoint free v).2)
  have := kc.sign (.inl rfl) ct kt
  have := kd.sign (.inr rfl) dt kt
  omega

end Vertex
end RACatalog.S0N2.RA79.PageCover
