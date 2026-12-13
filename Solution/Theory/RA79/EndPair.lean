/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Solution.Theory.RA79.SeparatedEnds

/-! # Returns of opposite red signs at one end -/

@[expose] public section
namespace RACatalog.S0N2.RA79.PageCover.Vertex.EndReturn
open Deletion
variable {X : Type*} {M : code.Rep X} {A B C H D : Vertex M} {b d : ℕ}
  (m : EndReturn A B C b d) (n : EndReturn A H D b (3 - d))
  (all : SeparatedEnds M)

include m in
/-- At a point shared by the two end supports, the simultaneous
red edge fixes every internal sign in the second support. -/
theorem secondSign {x z : X} (ax : A.val x) (bx : B.val x) (bz : B.val z)
    (r : Red (M.L x z)) : M.L x z = d := by
  classical
  obtain ⟨l,_,h,_,_,_,p,_,_,u,v,_⟩ := m.sample {x,z}
  have xh := (v x (by simp)).1.mp bx
  have hx := (cyc m.red p (reverseRed M ((u x (by simp)).1.mp ax)) (reverseRed M xh)).2
  have := (cyc r rfl xh ((v z (by simp)).1.mp bz)).1
  have := rev m.red hx
  have := m.red
  unfold Red at r this
  omega

include m n all in
/-- A sample of C belongs to A and B and has external neighbours
of both red signs. The opposite return excludes membership in H. -/
theorem excludes : ¬ C.Adj H := by
  classical
  intro ch
  have s := C.property.finiteExceptions
  obtain ⟨x,o,⟨hx,ax,bx⟩,_⟩ := From.meetTest ch
    ((m.reverse.fromMiddle all).both (m.fromMiddle all)) s.toFinset
  have ext : External M C.val x := by
    by_contra bad
    exact o (s.mem_toFinset.mpr bad)
  obtain ⟨z,cz,xz⟩ := ext (3 - d) (rr m.red)
  have r : Red (M.L x z) := xz.symm ▸ rr m.red
  have k := m.red
  unfold Red at k
  have az := (m.cover z).resolve_right (not_or.mpr ⟨fun bz ↦ by
    have := m.secondSign ax bx bz r; omega,cz⟩)
  have := n.reverse.secondSign hx ax az r
  omega

include m n all in
theorem chord : B.Adj H := by
  have noH : ¬ EndFrom M H.val C.val b :=
    fun h ↦ m.excludes n all ((all.back m.blue h).fromLimit C.property)
  have hit : EndFrom M H.val B.val b := by
    intro F
    obtain ⟨x,o,⟨a,c⟩,t,u⟩ := ((endAvoid (all.miss m.blue m.leftEnd n.rightEnd)).pair
      (endAvoid noH)).sample n.rightEnd F
    exact ⟨x,o,((m.cover x).resolve_left a).resolve_right c,t,u⟩
  exact (all.back m.blue hit).fromLimit B.property

include m n all in
/-- Force the middle of the first return into the second middle
support by using the order imposed by the second return. -/
theorem sharedTest : ∃ F : Finset X, ∀ h ∉ F, ∀ w ∉ F, M.L h w = b →
    (∀ x ∈ F, (B.val x ↔ Red (M.L x h)) ∧ (Red (M.L x h) ∨ M.L x h = b)) →
    (∀ x ∈ F, C.val x ↔ Red (M.L x w)) → A.val w ∧ D.val w := by
  classical
  have ch := m.excludes n all
  have db := n.excludes (by rw [rd m.red]; exact m) all
  have noD : ¬ EndFrom M B.val D.val b :=
    fun h ↦ db ((all.back m.blue h).fromLimit D.property)
  obtain ⟨U,u⟩ := (endAvoid (all.miss m.blue m.leftEnd m.rightEnd)).pair (endAvoid noD)
  obtain ⟨V,v⟩ := (m.reverse.fromMiddle all).both (forcesNotOfNotFrom ch)
  refine ⟨U ∪ V,fun h o w l hw e f ↦ ?_⟩
  obtain ⟨p,q⟩ := u h (fun z ↦ o (by simp [z])) (fun x z ↦ e x (by simp [z]))
  obtain ⟨a,r⟩ := v w (fun z ↦ l (by simp [z])) (fun x z ↦ f x (by simp [z]))
  exact ⟨a,by
    by_contra no
    exact n.order r no p q hw⟩

include m n all in
theorem shared : From M C.val (fun w ↦ A.val w ∧ D.val w) := by
  classical
  obtain ⟨E,e⟩ := m.sharedTest n all
  intro F
  obtain ⟨_,_,h,o,w,l,_,hw,_,_,p,t⟩ := m.sample (E ∪ F)
  exact ⟨w,fun z ↦ l (by simp [z]),e h (fun z ↦ o (by simp [z]))
    w (fun z ↦ l (by simp [z])) hw (fun x z ↦ p x (by simp [z])) (fun x z ↦ t x (by simp [z])),
    fun x z ↦ t x (by simp [z])⟩

include m all in
/-- Within the middle support the red direction into the first end
is determined by the sign of the return. -/
theorem sign {x p : X} (cx : C.val x) (ap : A.val p) (cp : C.val p)
    (xp : Red (M.L x p)) : M.L x p = d := by
  obtain ⟨a,u,v⟩ := (m.internal all).inside.hit m.red ap cp
  have i : C.InternalAt (3 - d) p := ⟨cp,a,u,rev m.red v⟩
  exact (rev (rr m.red) (i.sign (rr m.red) cx (reverseRed M xp))).trans (rd m.red)

variable {E K : Vertex M}

include m n all in
/-- On three successive returns with the same sign along the path,
no point belongs to all three middle supports. Test the central return
against both neighbours at once. Any point in the triple intersection
would have both red labels to the very same middle sample. -/
theorem noThreeMiddles (o : EndReturn B K E (7 - b) d)
    (x : X) (cx : C.val x) (dx : D.val x) (ex : E.val x) : False := by
  classical
  obtain ⟨F,f⟩ := m.sharedTest n all
  obtain ⟨G,g⟩ := m.reverse.sharedTest (by rw [rd m.red]; exact o) all
  obtain ⟨l,u,h,v,p,w,_,hp,pl,s,t,e⟩ := m.sample (insert x (F ∪ G))
  obtain ⟨ap,dp⟩ := f h (fun z ↦ v (by simp [z])) p (fun z ↦ w (by simp [z])) hp
    (fun z i ↦ t z (by simp [i])) (fun z i ↦ e z (by simp [i]))
  obtain ⟨bp,ep⟩ := g l (fun z ↦ u (by simp [z])) p (fun z ↦ w (by simp [z]))
    (flip M m.blue pl) (fun z i ↦ s z (by simp [i])) (fun z i ↦ e z (by simp [i]))
  have xp := (e x (by simp)).mp cx
  have := n.sign all dx ap dp xp
  have := o.sign all ex bp ep xp
  have r := m.red
  unfold Red at r
  omega

include m n all in
/-- The four end supports of such a path already cover the base. -/
theorem fourCover (o : EndReturn B K E (7 - b) d) (x : X) :
    H.val x ∨ A.val x ∨ B.val x ∨ K.val x := by
  by_contra! bad
  obtain ⟨h,a,u,k⟩ := bad
  exact m.noThreeMiddles n all o x
    (((m.cover x).resolve_left a).resolve_left u)
    (((n.cover x).resolve_left a).resolve_left h)
    (((o.cover x).resolve_left u).resolve_left k)

end RACatalog.S0N2.RA79.PageCover.Vertex.EndReturn
