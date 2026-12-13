/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Solution.Theory.RA79.AnchorSquare

/-! # Two returns through the same extreme point -/

@[expose] public section
namespace RACatalog.S0N2.RA79.PageCover.Vertex
open Deletion Filter
variable {X : Type*} {M : code.Rep X} {A B C L D : Vertex M} {b d : ℕ}
  (free : ∀ x y c e, ¬ HalfGraph M x y c e)

/-- The direction b points to the end of the leaf B. -/
def CanCentre (A B : Vertex M) (b : ℕ) :=
  if b = 3 then ∃ C, Sampling M A.val B.val C true
  else ∃ C, Sampling M B.val A.val C false

theorem CanCentre.interpolate {I J : Vertex M} (h : CanCentre I J b) (blue : Blue b) :
    ∃ A, Mid I J A b ∧ Interpolates I J A b := by
  rcases blue with rfl|rfl
  · obtain ⟨D,p,n,o,t,c⟩ := (ite_eq_left rfl : CanCentre I J 3 = _).mp h
    change Centre M I.val J.val D at c
    exact ⟨⟨D,c.right.limit⟩,⟨c,t,n,o⟩,p⟩
  obtain ⟨D,p,n,o,t,c⟩ := (ite_eq_right (by decide : (4:ℕ) ≠ 3) : CanCentre I J 4 = _).mp h
  change Centre M I.val J.val D at c
  refine ⟨⟨D,c.right.limit⟩,⟨c,t,fun x u v ↦ n x v u,
    fun x y s t u v e ↦ o y x u v s t (flip M (.inr rfl) e)⟩,?_⟩
  intro x y s t u v F
  obtain ⟨w,r,⟨i,j⟩,e⟩ := p y x u v s t F
  exact ⟨w,r,⟨flip M (.inl rfl) j,flip M (.inl rfl) i⟩,e⟩

theorem CanCentre.mid (p : CanCentre A B b) (blue : Blue b) :
    ∃ C, Mid A B C b := by
  obtain ⟨D,m,_⟩ := p.interpolate blue
  exact ⟨D,m⟩

include free in
private theorem fixedCentre (blue : Blue b) (ab : A.Adj B) (no : ¬ CanCentre A B b)
    (r : IteratedReturn M b A.val B.val C.val) : Mid B A C (7 - b) := by
  rcases blue with rfl|rfl
  · rcases r.low.centres free B.property C.property ab with ⟨s,_⟩|⟨⟨_,n,o,h,c⟩,_⟩
    · exact (no (by exact ⟨_,s⟩)).elim
    exact ⟨c,h,fun x u v ↦ n x v u,fun x y s t u v e ↦ o y x u v s t (flip M (.inr rfl) e)⟩
  rcases r.high.centres free A.property C.property (ab.symm free) with ⟨⟨_,n,o,h,c⟩,_⟩|⟨s,_⟩
  · exact ⟨c,h,n,o⟩
  exact (no (by exact ⟨_,s⟩)).elim

private def Together (A B L : Vertex M) (b : ℕ) (C D : X → Prop) :=
  ∀ F : Finset X, ∃ h ∉ F, ∃ U V, A.val h ∧ L.val h ∧
    Anchored M b A.val h U ∧ Anchored M b L.val h V ∧
    ∀ t ∈ F, (B.val t ↔ Red (M.L t h)) ∧ (Red (M.L t h) ∨ M.L t h = b) ∧
      (C t ↔ U t) ∧ (D t ↔ V t)

include free in
private theorem paired (blue : Blue b) (a : A.EndAt (7 - b)) (l : L.EndAt (7 - b))
    (s : B.EndAt b) (ab : A.Adj B) (lb : L.Adj B) :
    ∃ C D : Vertex M, IteratedReturn M b A.val B.val C.val ∧
      IteratedReturn M b L.val B.val D.val ∧ Together A B L b C.val D.val := by
  classical
  obtain ⟨E,t⟩ := observe free (Set.toFinite ({A,L} : Set (Vertex M))) B
  choose h o g using fun F : Finset X ↦ s (E ∪ F)
  have obs (F) := t (h F) (fun m ↦ o F (Finset.mem_union_left _ m))
    (fun x m ↦ (g F x (Finset.mem_union_left _ m)).1)
  have ah (F) := (obs F A (by simp)).mpr (ab.symm free)
  have lh (F) := (obs F L (by simp)).mpr (lb.symm free)
  choose U u using fun F ↦ EndLimit.anchor blue a (ah F)
  choose V v using fun F ↦ EndLimit.anchor blue l (lh F)
  let W := Ultrafilter.of (atTop : Filter (Finset X))
  obtain ⟨C,_,e⟩ := cluster U W
  obtain ⟨D,_,f⟩ := cluster V W
  have near : Together A B L b C D := by
    intro F
    have sub : ∀ᶠ G in (W : Filter (Finset X)), F ⊆ G :=
      (eventually_ge_atTop F).filter_mono (Ultrafilter.of_le _)
    obtain ⟨G,z,p,q⟩ := (sub.and ((e F).and (f F))).exists
    have r := fun x (m : x ∈ F) ↦ g G x (Finset.mem_union_right _ (z m))
    exact ⟨h G,fun m ↦ o G (Finset.mem_union_right _ (z m)),_,_,ah G,lh G,u G,v G,
      fun x m ↦ ⟨(r x m).1,(r x m).2,p x m,q x m⟩⟩
  have one : IteratedReturn M b A.val B.val C := by
    intro F
    obtain ⟨h,o,U,_,p,_,r,_,w⟩ := near F
    exact ⟨h,o,U,p,r,fun x m ↦ ⟨(w x m).1,(w x m).2.1,(w x m).2.2.1⟩⟩
  have two : IteratedReturn M b L.val B.val D := by
    intro F
    obtain ⟨h,o,_,V,_,q,_,r,w⟩ := near F
    exact ⟨h,o,V,q,r,fun x m ↦ ⟨(w x m).1,(w x m).2.1,(w x m).2.2.2⟩⟩
  exact ⟨⟨C,one.limit⟩,⟨D,two.limit⟩,one,two,near⟩

include free in
/-- Internal directions at B in the two middle supports determine
incompatible roles in B for any common predecessor of the anchor. -/
private theorem forbid (m : Mid B A C (7 - b)) (blue : Blue b) (r : Red d)
    (a : Forces M B.val (A.InternalAt (3 - d))) (c : Forces M B.val (C.InternalAt d)) :
    ∃ F : Finset X, ∀ h U, ¬ B.val h → A.InternalAt (3 - d) h → C.InternalAt d h →
      Anchored M b A.val h U → (∀ z ∈ F, C.val z ↔ U z) →
      ∀ t, B.val t → M.L t h = b → B.InternalAt d t := by
  classical
  have ba : B.Inside A (3 - d) := a.fromLimit B.property
  have bc : B.Inside C d := c.fromLimit B.property
  have no : ¬ C.Inside B d := fun e ↦ Inside.opposed free bc e r
  obtain ⟨E,e⟩ := forcesNotOfNotFrom no
  obtain ⟨G,g⟩ := C.property.contactTest free B.property
  refine ⟨E ∪ G,fun h U nb ah ch u near t bt th ↦ ?_⟩
  have na : ¬ A.val t := by
    intro at'
    have eq := ba.coversIntersection (rr r) nb ah.1 (fun p hp np ↦
      ((m.centre.cover p).resolve_left np).resolve_right (fun cp ↦ by
        have := ch.sign r cp (hp.symm ▸ rr r)
        unfold Red at r
        omega)) bt at'
    exact rb (eq.symm ▸ rr r) (br blue) (flip M blue th)
  obtain ⟨w,o,p⟩ := u.limit (insert t (E ∪ G))
  have q (x) (l : x ∈ E ∪ G) := (near x l).trans (p x (by simp [l]))
  have bw := (g w (fun l ↦ o (by simp [l])) (fun x l ↦ q x (by simp [l]))).mpr
    (m.right.symm free)
  have n := e w (fun l ↦ o (by simp [l])) (fun x l ↦ q x (by simp [l]))
  have ne : M.L w t ≠ d := fun z ↦ n ⟨bw,t,bt,z⟩
  have tw := (p t (by simp)).mp (u.below blue na th)
  have := rev tw rfl
  exact ⟨bt,w,bw,by unfold Red at tw r; omega⟩

include free in
private theorem incompatible (blue : Blue b) (m : Mid B A C (7 - b)) (n : Mid B L D (7 - b))
    (near : Together A B L b C.val D.val)
    (a : Forces M B.val (A.InternalAt 2)) (c : Forces M B.val (C.InternalAt 1))
    (l : Forces M B.val (L.InternalAt 1)) (d : Forces M B.val (D.InternalAt 2)) : False := by
  classical
  obtain ⟨E,e⟩ := forbid free m blue (.inl rfl) a c
  obtain ⟨F,f⟩ := forbid free n blue (.inr rfl) l d
  obtain ⟨G,g⟩ := a.both (c.both (l.both (d.both (forcesNotOfNotFrom (irreflexive free B)))))
  obtain ⟨H,u⟩ := observe free (Set.toFinite ({A,C,L,D} : Set (Vertex M))) C
  obtain ⟨h,o,U,V,_,_,hu,hv,p⟩ := near (E ∪ F ∪ G)
  obtain ⟨ah,ch,lh,dh,nb⟩ := g h (fun z ↦ o (by simp [z])) (fun x z ↦ (p x (by simp [z])).1)
  obtain ⟨k,v,Y,_,_,_,ky,_,q⟩ := near (insert h (G ∪ H))
  obtain ⟨_,ck,_,dk,_⟩ := g k (fun z ↦ v (by simp [z])) (fun x z ↦ (q x (by simp [z])).1)
  have hk := (q h (by simp)).2.1.resolve_left (mt (q h (by simp)).1.mpr nb)
  obtain ⟨_,y,out,_,up,_,t⟩ := ky (insert h H)
  have hy := (t h (by simp)).2.2.mp ((q h (by simp)).2.2.1.mp ch.1)
  have oy := u y (fun z ↦ out (by simp [z])) (fun x z ↦
    (q x (by simp [z])).2.2.1.trans (t x (by simp [z])).2.2)
  obtain ⟨z,yz,zh⟩ := middle M blue (reverseRed M hy)
  have kz : Red (M.L k z) := by
    by_contra bad
    exact tri blue hk (step M blue up yz bad) zh
  have bz : B.val z := by
    by_contra no
    have side {P R : Vertex M} (s : Mid B P R (7 - b)) (py : ¬ P.val y) (ry : ¬ R.val y) :
        R.val z := by
      by_contra rz
      exact s.order y z py ry no rz (flip M blue yz)
    have cz := side m (mt (oy A (by simp)).mp (m.disjoint free m).1)
      (mt (oy C (by simp)).mp (irreflexive free C))
    have dz := side n (mt (oy L (by simp)).mp (m.disjoint free n).1)
      (mt (oy D (by simp)).mp (m.disjoint free n).2)
    have := ck.sign (.inl rfl) cz kz
    have := dk.sign (.inr rfl) dz kz
    omega
  have s := e h U nb ah ch hu (fun x i ↦ (p x (by simp [i])).2.2.1) z bz zh
  obtain ⟨_,w,bw,r⟩ := f h V nb lh dh hv (fun x i ↦ (p x (by simp [i])).2.2.2) z bz zh
  have := s.sign (.inl rfl) bw (.inr r)
  omega

include free in
/-- A pair of adjacent leaves at the same end cannot both be forced to
return through B as centre. No finiteness of either end is required. -/
theorem centreOnTriangle (blue : Blue b) (a : A.EndAt (7 - b)) (l : L.EndAt (7 - b))
    (s : B.EndAt b) (ab : A.Adj B) (lb : L.Adj B) (al : A.Adj L) :
    CanCentre A B b ∨ CanCentre L B b := by
  by_contra! no
  obtain ⟨C,D,r,t,near⟩ := paired free blue a l s ab lb
  have m := fixedCentre free blue ab no.1 r
  have n := fixedCentre free blue lb no.2 t
  obtain ⟨G⟩ := diagram free A
  have u := G.forceEdge free m.left (al.symm free) n.left
  have v := G.forceEdge free n.left al m.left
  have w := G.forceInternal free (A := B) (B := A) (C := C) m.centre.cover
    m.left m.right lb (al.symm free)
  have x := G.forceInternal free (A := B) (B := L) (C := D) n.centre.cover
    n.left n.right ab al
  have signs : (G.label B L = 2 ∧ G.label L B = 1 ∧ G.label B A = 1 ∧ G.label A B = 2) ∨
      (G.label B L = 1 ∧ G.label L B = 2 ∧ G.label B A = 2 ∧ G.label A B = 1) := by
    have p := G.cycSign m.left n.left al
    have q := G.reverse m.left
    have z := G.reverse n.left
    have h := (G.red _ _).mp m.left
    have i := (G.red _ _).mp n.left
    have j := (G.red _ _).mp ab
    have k := (G.red _ _).mp lb
    unfold Diagram.arrow at p q z
    unfold Red at h i j k
    omega
  rcases signs with ⟨f,g,h,i⟩|⟨f,g,h,i⟩
  · exact incompatible free blue m n near (f ▸ u) (g ▸ w) (h ▸ v) (i ▸ x)
  have swap : Together L B A b D.val C.val := by
    intro F
    obtain ⟨y,o,U,V,j,k,p,q,z⟩ := near F
    exact ⟨y,o,V,U,k,j,q,p,fun x e ↦ ⟨(z x e).1,(z x e).2.1,(z x e).2.2.symm⟩⟩
  exact incompatible free blue n m swap (h ▸ v) (i ▸ x) (f ▸ u) (g ▸ w)

include free in
theorem oneCentre {I J : Vertex M} (blue : Blue b) (i : I.EndAt (7 - b)) (j : J.EndAt b)
    (ij : I.Adj J) : CanCentre I J b ∨ CanCentre J I (7 - b) := by
  have one {U V : Vertex M} (u : U.EndAt 4) (v : V.EndAt 3) (uv : U.Adj V) :
      CanCentre U V 3 ∨ CanCentre V U 4 := by
    simp only [CanCentre,ite_true,show (4:ℕ) ≠ 3 by decide,ite_false]
    rcases lowCentreOrAccumulation free u v uv with a|⟨_,k,_⟩
    · exact .inl a
    exact .inr ⟨_,k⟩
  rcases blue with rfl|rfl
  · exact one i j ij
  exact (one j i (ij.symm free)).symm

end RACatalog.S0N2.RA79.PageCover.Vertex
