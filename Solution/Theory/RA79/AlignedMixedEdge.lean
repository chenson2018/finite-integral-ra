/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Solution.Theory.RA79.EndSkip

/-! # A mixed end contact under end agreement -/

@[expose] public section
namespace RACatalog.S0N2.RA79.PageCover.Vertex
open Deletion
variable {X : Type*} {M : code.Rep X}
  {A B C D E H P Q R S T : Vertex M}

namespace EndReturn

variable (m : EndReturn A B P 3 1) (n : EndReturn B C Q 4 1)
    (s : EndReturn C D R 3 1) (t : EndReturn D E S 4 1) (u : EndReturn E H T 3 1)
    (all : SeparatedEnds M)

include m n t u all in
/-- The first bend misses H. If H meets B, the edge from the
B sample to the bend opposes the chord on D,H. Otherwise both
first middle supports contain the extreme H samples. -/
private theorem far {v p z : X} (dv : D.val v) (hv : H.val v ↔ B.Adj H)
    (hp : P.Adj H → H.val p) (vz : M.L v z = 1) (zp : M.L z p = 1)
    (bp : B.val p) (qp : Q.val p) : ¬ H.val z := by
  classical
  intro hz
  by_cases hb : B.Adj H
  · obtain ⟨x,i,hx⟩ := t.witness u all
    have hd := all.same u.blue t.leftEnd u.rightEnd (t.secondEdge u all)
    exact i.noReverse hx hd ⟨hv.mpr hb,z,hz,vz⟩ dv
  have bh : ¬ H.Adj B := fun r ↦ hb ((all.same u.blue u.rightEnd m.rightEnd r).fromLimit B.property)
  obtain ⟨F,f⟩ := (endAvoid (all.miss u.blue m.leftEnd u.rightEnd)).pair
    (((all.sameTest u.blue u.rightEnd m.rightEnd).atEnd 3).pair
      (endAvoid (all.miss u.blue n.rightEnd u.rightEnd)))
  have mid (h : X) (o : h ∉ F) (w : ∀ x ∈ F, (H.val x ↔ Red (M.L x h)) ∧
      (Red (M.L x h) ∨ M.L x h = 3)) : P.val h ∧ Q.val h := by
    obtain ⟨a,b,c⟩ := f h o w
    exact ⟨((m.cover h).resolve_left a).resolve_left (mt b.mp bh),
      ((n.cover h).resolve_left (mt b.mp bh)).resolve_left c⟩
  have ph : P.Adj H := by
    have hit : EndForces M H.val P.val 3 := ⟨F,fun h o w ↦ (mid h o w).1⟩
    exact (all.back u.blue (hit.sample u.rightEnd)).fromLimit P.property
  obtain ⟨h,o,w⟩ := u.rightEnd (insert z (insert p F))
  have qh := (mid h (fun j ↦ o (by simp [j])) (fun x j ↦ w x (by simp [j]))).2
  have zh := (w z (by simp)).1.mp hz
  have pH := (w p (by simp)).1.mp (hp ph)
  have one := n.sign all qh bp qp (reverseRed M pH)
  have two := rev (.inl rfl) (redTriangle M zp zh pH).1
  omega

include m n s t u all in
/-- Five successive signed returns cannot avoid all mixed contacts.
Test the first bend against the last two middle supports, then use
the contact forced on the final middle. -/
theorem five : False := by
  classical
  have db := all.same m.blue s.rightEnd m.rightEnd
    ((all.same m.blue m.rightEnd s.rightEnd (n.secondEdge s all)).fromLimit D.property)
  have test : EndForces M B.val (fun x ↦ T.Adj B → T.val x) 3 := by
    by_cases h : T.Adj B
    · obtain ⟨F,f⟩ := u.middleTest all m.rightEnd m.blue h
      exact ⟨F,fun x o v _ ↦ f x o v⟩
    exact ⟨∅,fun _ _ _ a ↦ (h a).elim⟩
  obtain ⟨F,f⟩ := (db.atEnd 3).pair
    (((all.sameTest m.blue m.rightEnd u.rightEnd).atEnd 3).pair test)
  have g' : Forces M P.val (fun x ↦ P.Adj H → H.val x) := by
    by_cases h : P.Adj H
    · obtain ⟨G,g⟩ := all.back u.blue ((m.middleTest all u.rightEnd u.blue h).sample u.rightEnd)
      exact ⟨G,fun x o v _ ↦ g x o v⟩
    exact ⟨∅,fun _ _ _ a ↦ (h a).elim⟩
  obtain ⟨G,g⟩ := g'
  obtain ⟨v,o,p,r,z,vz,zp,ap,bp,qp,az,cz,_,i,j⟩ := m.bend n all (F ∪ G)
  obtain ⟨dv,hv,tv⟩ := f v (fun k ↦ o (by simp [k])) (fun x k ↦ i x (by simp [k]))
  have hp := g p (fun k ↦ r (by simp [k])) (fun x k ↦ j x (by simp [k]))
  have a : A.InternalAt 1 z := ⟨az,p,ap,zp⟩
  obtain ⟨dz,ez⟩ := m.skip n all s t dv vz a cz
  have hz := m.far n t u all dv hv hp vz zp bp qp
  have sz := ((t.cover z).resolve_left dz).resolve_left ez
  have tz := ((u.cover z).resolve_left ez).resolve_left hz
  rcases n.last s t u all with tb|tc
  · exact t.noInternal u all sz ⟨tz,v,tv tb,rev (.inl rfl) vz⟩
  have ac := m.secondEdge n all
  have ca := all.same n.blue m.leftEnd n.rightEnd ac
  obtain ⟨I,k⟩ := a.chordRight cz ca az cz
  have ce := all.same n.blue t.rightEnd s.leftEnd
    ((all.same n.blue s.leftEnd t.rightEnd (s.secondEdge t all)).fromLimit E.property)
  obtain ⟨J,q⟩ := (ce.atEnd 4).pair (u.middleTest all n.rightEnd n.blue tc)
  obtain ⟨c,w,y,_,x,cx,xy,by',_,_,bx,dx,_,e,_⟩ := n.bend s all (I ∪ J)
  have zc := k c (fun h ↦ w (by simp [h])) (fun u h ↦ (e u (by simp [h])).1)
  obtain ⟨ce,ct⟩ := q c (fun h ↦ w (by simp [h])) (fun u h ↦ e u (by simp [h]))
  obtain ⟨ex,hx⟩ := n.skip s all t u ce cx ⟨bx,y,by',xy⟩ dx
  have tx := ((u.cover x).resolve_left ex).resolve_left hx
  have h : T.InternalAt 1 c := ⟨ct,x,tx,cx⟩
  have := h.sign (.inl rfl) tz (reverseRed M (.inl zc))
  have := rev (.inl rfl) zc
  omega

end EndReturn

theorem not_separatedEnds [Nonempty X] (all : SeparatedEnds M) : False := by
  obtain ⟨x⟩ := ‹Nonempty X›
  obtain ⟨A,a,_⟩ := signedEnd (M := M) (.inr rfl) x (.inl rfl)
  have k : Blue 3 := .inl rfl
  have l : Blue 4 := .inr rfl
  have r : Red 1 := .inl rfl
  obtain ⟨B,h,i⟩ := a.jointEdge k r
  obtain ⟨C,c,j⟩ := h.jointEdge l r
  obtain ⟨D,d,v⟩ := c.jointEdge k r
  obtain ⟨E,e,w⟩ := d.jointEdge l r
  obtain ⟨H,g,z⟩ := e.jointEdge k r
  obtain ⟨P,m⟩ := i.complete k r
  obtain ⟨Q,n⟩ := j.complete l r
  obtain ⟨R,s⟩ := v.complete k r
  obtain ⟨S,t⟩ := w.complete l r
  obtain ⟨T,u⟩ := z.complete k r
  exact m.five n s t u all

theorem alignedMixedEdge [Nonempty X] (all : EndAgreement M) :
    ∃ A B : Vertex M, A.EndAt 4 ∧ B.EndAt 3 ∧ A.Adj B := by
  by_contra! miss
  refine not_separatedEnds (M := M) ⟨fun {_ _} _ {_} a ↦ a.force all,
    fun {_ _ _} k _ a _ ↦ a.forceEnd all.reflect k,?_⟩
  intro b A B k a h v
  rcases k with rfl|rfl
  · exact miss A B a h ((v.force all).fromLimit A.property)
  exact miss B A h a v.fromSupport

end RACatalog.S0N2.RA79.PageCover.Vertex
