/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Solution.Theory.RA79.Deletion
public import Solution.Theory.RA79.Building

/-!
# Independent partial orders in representations of 79₈₃

With all other data on a pair fixed, record the three labels obtained
when the pair is incomparable, increasing or decreasing in an auxiliary
partial order. If that order can vary freely on triples and does not
reverse a blue edge, then it has no effect on the labels.
-/

@[expose] public section
namespace RACatalog.S0N2.RA79.Poset
open Deletion

/-- Positions 0, 1 and 2 are incomparable, increasing and decreasing. -/
abbrev I := Fin 3

/-- The two legs followed by the chord of a partial order triangle. -/
def Fits (i j k : I) : Prop :=
  (i = j → i ≠ 0 → k = i) ∧ (i = 0 → j ≠ 0 → k = 0 ∨ k = j) ∧
  (j = 0 → i ≠ 0 → k = 0 ∨ k = i)

/-- Only one blue direction can occur with the remaining pair data fixed. -/
structure Profile where
  l : I → ℕ
  range : ∀ i, Red (l i) ∨ Blue (l i)
  fixed : ∀ i j, Blue (l i) → Blue (l j) → l i = l j

variable {X : Type*} {M : code.Rep X} {x y z : X} {s : I} {a b : ℕ}

/-- A profile on each ordered pair, together with its realized position.
Only the three-point consequences of genericity are required. -/
structure Generic (M : code.Rep X) where
  f : X → X → Profile
  p : X → X → I
  actual : ∀ x y, x ≠ y → (f x y).l (p x y) = M.L x y
  legal : ∀ x y z, x ≠ y → y ≠ z → x ≠ z → ∀ i j k, Fits i j k →
    code.cyc ((f x y).l i) ((f y z).l j) ((f x z).l k) = true
  fits : ∀ x y z, x ≠ y → y ≠ z → x ≠ z → Fits (p x y) (p y z) (p x z)
  /-- Reposition the pair, retaining the profiles to a third point. -/
  move : ∀ x y z, x ≠ y → ∀ k, ∃ u v, u ≠ v ∧ f u v = f x y ∧ p u v = k ∧
    (x ≠ z → y ≠ z → ∃ t, u ≠ t ∧ v ≠ t ∧ f u t = f x z ∧
      f t u = f z x ∧ f v t = f y z ∧ f t v = f z y)

private def Law (a b c : ℕ) : Prop :=
  (Red a → Red b → Red c → a = b ∧ a + c = 3) ∧
  (Blue a → a = b → Blue c → a = c)

private def Tri (U V W : Profile) := ∀ i j k, Fits i j k → Law (U.l i) (V.l j) (W.l k)

private def Square (U V W : Profile) (s : I) (d : ℕ) :=
  Tri U V W ∧ ∃ i j, Fits i j s ∧ U.l i = d ∧ V.l j = d

variable (G : Generic M)

private theorem tri (xy : x ≠ y) (yz : y ≠ z) (xz : x ≠ z) :
    Tri (G.f x y) (G.f y z) (G.f x z) := by
  intro i j k fits
  have h := G.legal x y z xy yz xz _ _ _ fits
  have law : ∀ i j k : Fin 5, code.cyc i j k = true → Law i j k := by
    unfold Law Red Blue
    decide +kernel
  have bd (P : Profile) (i) : P.l i < 5 := by
    have t := P.range i
    unfold Red Blue at t
    omega
  exact law ⟨_,bd _ _⟩ ⟨_,bd _ _⟩ ⟨_,bd _ _⟩ h

private theorem avoids {U : Profile} (bb : Blue b) (e : U.l s = b) :
    ∀ i, U.l i ≠ 7 - b := by
  intro i h
  have t := U.fixed s i (e.symm ▸ bb) (h.symm ▸ br bb)
  unfold Blue at bb
  omega

private theorem square (xy : x ≠ y) (z : X) (s : I) (d : ℕ)
    (hd : Red d ∨ Blue d) (ok : code.cyc d d ((G.f x y).l s) = true) :
    ∃ u v w, u ≠ w ∧ w ≠ v ∧ u ≠ v ∧ G.f u v = G.f x y ∧ Square (G.f u w) (G.f w v) (G.f x y) s d ∧
      (x ≠ z → y ≠ z → ((∀ i, (G.f x z).l i ≠ d) ∨ (∀ i, (G.f z y).l i ≠ d)) →
        ∃ t, u ≠ t ∧ v ≠ t ∧ w ≠ t ∧ G.f u t = G.f x z ∧
        G.f t u = G.f z x ∧ G.f v t = G.f y z ∧ G.f t v = G.f z y) := by
  obtain ⟨u,v,uv,f,p,m⟩ := G.move x y z xy s
  have l : d < code.k := by change d < 5; unfold Red Blue at hd; omega
  obtain ⟨w,h,j⟩ := M.wit u v d d l l (by rw [← G.actual u v uv,f,p]; exact ok)
  have uw : u ≠ w := by rintro rfl; rw [M.L_self] at h; unfold Red Blue at hd; omega
  have wv : w ≠ v := by rintro rfl; rw [M.L_self] at j; unfold Red Blue at hd; omega
  refine ⟨u,v,w,uw,wv,uv,f,⟨f ▸ tri G uw wv uv,_,_,?_,(G.actual u w uw).trans h,
    (G.actual w v wv).trans j⟩,?_⟩
  · rw [← p]
    exact G.fits _ _ _ uw wv uv
  intro xz yz avoid
  obtain ⟨t,ut,vt,a,b,c,e⟩ := m xz yz
  refine ⟨t,ut,vt,?_,a,b,c,e⟩
  rintro rfl
  rcases avoid with n|n
  · rw [← a] at n
    exact n _ ((G.actual u w uw).trans h)
  rw [← e] at n
  exact n _ ((G.actual w v wv).trans j)

/-- A square distinguishing a strict comparison from incomparability
forces both legs to make the same strict comparison. -/
private theorem forced {U V W : Profile} {d : ℕ} (hs : s ≠ 0)
    (sq : Square U V W s d) (bad : ¬ Law d d (W.l 0)) :
    U.l s = d ∧ V.l s = d ∧ (∀ i, i ≠ s → U.l i ≠ d ∧ V.l i ≠ d) := by
  obtain ⟨t,i,j,h,e,f⟩ := sq
  have both : i = s ∧ j = s := by
    by_contra n
    apply bad
    have r := t i j 0 (by unfold Fits at *; grind)
    rwa [e,f] at r
  obtain ⟨ei,ej⟩ := both
  subst i j
  refine ⟨e,f,fun k n ↦ ⟨fun a ↦ bad ?_, fun a ↦ bad ?_⟩⟩
  · simpa only [a,f] using t k s 0 (by unfold Fits; grind)
  · simpa only [e,a] using t s k 0 (by unfold Fits; grind)

private theorem redLegs {U V W : Profile} (hs : s ≠ 0) (ra : Red a)
    (f : W.l 0 = a) (sq : Square U V W s a) :
    U.l s = a ∧ V.l s = a ∧ Blue (U.l 0) ∧ Blue (V.l 0) := by
  obtain ⟨e,g,_⟩ := forced hs sq (by rw [f]; unfold Law Red Blue; unfold Red at ra; omega)
  have h := sq.1 0 s 0 (by unfold Fits; grind)
  have k := sq.1 s 0 0 (by unfold Fits; grind)
  rw [f,g] at h
  rw [f,e] at k
  have u := U.range 0
  have v := V.range 0
  refine ⟨e,g,u.resolve_left fun a ↦ ?_,v.resolve_left fun b ↦ ?_⟩
  · have := h.1 a ra ra
    omega
  have := k.1 ra b ra
  omega

private theorem blueLegs {U V W : Profile} (hs : s ≠ 0) (ra : Red a) (bb : Blue b)
    (f : W.l 0 = b) (g : W.l s = a) (sq : Square U V W s (7 - b)) :
    U.l s = 7 - b ∧ V.l s = 7 - b ∧ U.l 0 = 3 - a ∧ V.l 0 = 3 - a := by
  obtain ⟨e,l,m⟩ := forced hs sq (by rw [f]; unfold Law Red Blue; unfold Blue at bb; omega)
  have h := sq.1 0 0 s (by unfold Fits; grind)
  rw [g] at h
  have u := (U.range 0).resolve_right fun w ↦
    (m 0 hs.symm).1 ((U.fixed 0 s w (e.symm ▸ br bb)).trans e)
  have v := (V.range 0).resolve_right fun w ↦
    (m 0 hs.symm).2 ((V.fixed 0 s w (l.symm ▸ br bb)).trans l)
  have t := h.1 u v ra
  exact ⟨e,l,by omega,by omega⟩

/-- A red square on a blue chord. At incomparability the two legs
turn blue in opposite directions. Split the first leg in blue and
consider its new midpoint's edge to the last vertex. -/
private theorem mixedLeft (hs : s ≠ 0) (ra : Red a) (bb : Blue b)
    (xy : x ≠ y) (yz : y ≠ z) (xz : x ≠ z)
    (e : (G.f x y).l 0 = b) (h : (G.f x y).l s = a)
    (j : (G.f y z).l 0 = 7 - b) (k : (G.f y z).l s = a)
    (f : (G.f x z).l 0 = a) (g : (G.f x z).l s = b) : False := by
  obtain ⟨u,v,w,uw,wv,_,_,sq,r⟩ := square G xy z s (7 - b) (.inr (br bb))
    (by rw [h]; rcases ra with rfl|rfl <;> rcases bb with rfl|rfl <;> decide)
  obtain ⟨p,q,m,n⟩ := blueLegs hs ra bb e h sq
  obtain ⟨t,ut,vt,wt,i,_,o,_⟩ := r xz yz (.inl (avoids bb g))
  have A := tri G uw wt ut s 0 s (by unfold Fits; grind)
  have B := tri G uw wt ut 0 0 0 (by unfold Fits; grind)
  have C := tri G wv vt wt 0 s 0 (by unfold Fits; grind)
  have D := tri G wv vt wt s 0 0 (by unfold Fits; grind)
  rw [i,g,p] at A
  rw [i,f,m] at B
  rw [o,k,n] at C
  rw [o,j,q] at D
  have l := (G.f w t).range 0
  rcases l with r|b
  · have := C.1 (rr ra) ra r
    omega
  have := A.2 (br bb) (D.2 (br bb) rfl b) bb
  unfold Blue at bb
  omega

/-- The corresponding obstruction with the second leg split. -/
private theorem mixedRight (hs : s ≠ 0) (ra : Red a) (bb : Blue b)
    (xy : x ≠ y) (yz : y ≠ z) (xz : x ≠ z)
    (e : (G.f x y).l 0 = 7 - b) (h : (G.f x y).l s = a)
    (j : (G.f y z).l 0 = b) (k : (G.f y z).l s = a)
    (f : (G.f x z).l 0 = a) (g : (G.f x z).l s = b) : False := by
  obtain ⟨u,v,w,uw,wv,_,_,sq,r⟩ := square G yz x s (7 - b) (.inr (br bb))
    (by rw [k]; rcases ra with rfl|rfl <;> rcases bb with rfl|rfl <;> decide)
  obtain ⟨p,q,m,n⟩ := blueLegs hs ra bb j k sq
  obtain ⟨t,ut,vt,wt,_,i,_,o⟩ := r xy.symm xz.symm (.inr (avoids bb g))
  have A := tri G wt.symm wv vt.symm 0 s s (by unfold Fits; grind)
  have B := tri G wt.symm wv vt.symm 0 0 0 (by unfold Fits; grind)
  have C := tri G ut.symm uw wt.symm s 0 0 (by unfold Fits; grind)
  have D := tri G ut.symm uw wt.symm 0 s 0 (by unfold Fits; grind)
  rw [o,g,q] at A
  rw [o,f,n] at B
  rw [i,h,m] at C
  rw [i,e,p] at D
  have l := (G.f t w).range 0
  rcases l with r|b
  · have := C.1 ra (rr ra) r
    omega
  have L := D.2 (br bb) rfl b
  have := A.2 b L.symm bb
  unfold Blue at bb
  omega

/-- Both legs turn blue in the direction of the original chord.
Splitting that chord in reverse blue at incomparability leaves
no label for the edge between the two midpoints. -/
private theorem double (hs : s ≠ 0) (ra : Red a) (bb : Blue b)
    (xy : x ≠ y) (yz : y ≠ z) (xz : x ≠ z)
    (e : (G.f x y).l 0 = b) (h : (G.f x y).l s = a)
    (j : (G.f y z).l 0 = b) (k : (G.f y z).l s = a)
    (f : (G.f x z).l 0 = a) (g : (G.f x z).l s = b) : False := by
  obtain ⟨u,v,w,uw,wv,_,_,⟨sq,i,l,t0,p,q⟩,r⟩ := square G xz y 0 (7 - b) (.inr (br bb))
    (by rw [f]; rcases ra with rfl|rfl <;> rcases bb with rfl|rfl <;> decide)
  have no (m n : I) (t : Fits m n s) (d : (G.f u w).l m = 7 - b)
      (c : (G.f w v).l n = 7 - b) : False := by
    have H := sq _ _ _ t
    rw [d,c,g] at H
    have := H.2 (br bb) rfl bb
    unfold Blue at bb
    omega
  have ns : ¬ Fits i l s := fun t ↦ no i l t p q
  obtain ⟨m,n,ml,in',mn,sm,sn⟩ :
      ∃ m n, Fits m l s ∧ Fits i n s ∧ Fits m n 0 ∧ Fits s 0 m ∧ Fits 0 n s := by
    by_cases z : i = 0
    · exact ⟨s,0,by unfold Fits at *; grind⟩
    exact ⟨0,s,by unfold Fits at *; grind⟩
  have M' := ((G.f u w).range m).resolve_right fun d ↦
    no m l ml (((G.f u w).fixed m i d (p.symm ▸ br bb)).trans p) q
  have N' := ((G.f w v).range n).resolve_right fun d ↦
    no i n in' p (((G.f w v).fixed n l d (q.symm ▸ br bb)).trans q)
  have H := sq _ _ _ mn
  rw [f] at H
  have signs := H.1 M' N' ra
  obtain ⟨t,ut,vt,wt,o,_,_,u'⟩ := r xy yz.symm (.inl (avoids bb e))
  have A := tri G ut wt.symm uw 0 0 i (by unfold Fits; grind)
  have B := tri G wt.symm wv vt.symm 0 l 0 (by unfold Fits; grind)
  have C := tri G ut wt.symm uw _ _ _ sm
  have D := tri G wt.symm wv vt.symm _ _ _ sn
  rw [o,e,p] at A
  rw [u',j,q] at B
  rw [o,h] at C
  rw [u',k] at D
  have T := (G.f t w).range 0
  rcases T with l|l
  · have := C.1 ra l M'
    have := D.1 l N' ra
    omega
  have L := B.2 l (by unfold Blue at *; by_contra n; have := A.2 bb (by omega) (br bb); omega) bb
  have := A.2 bb L.symm (br bb)
  unfold Blue at bb
  omega

/-- A red label at incomparability excludes blue at any strict comparison. -/
private theorem noNewBlue (hs : s ≠ 0) (xy : x ≠ y)
    (ra : Red ((G.f x y).l 0)) (bb : Blue ((G.f x y).l s)) : False := by
  generalize h : (G.f x y).l 0 = a at ra
  generalize k : (G.f x y).l s = b at bb
  obtain ⟨u,v,w,uw,wv,uv,eq,⟨t,i,j,m,e,f⟩,_⟩ := square G xy x s a (.inl ra)
    (by rw [k]; rcases ra with rfl|rfl <;> rcases bb with rfl|rfl <;> decide)
  obtain ⟨p,q,c,d⟩ := redLegs hs ra h (U := G.f u w) (V := G.f w v) ⟨t,i,j,m,e,f⟩
  rw [← eq] at h k
  by_cases c' : (G.f u w).l 0 = b
  · by_cases d' : (G.f w v).l 0 = b
    · exact double G hs ra bb uw wv uv c' p d' q h k
    exact mixedLeft G hs ra bb uw wv uv c' p (by unfold Blue at *; omega) q h k
  have g : (G.f u w).l 0 = 7 - b := by unfold Blue at *; omega
  by_cases d' : (G.f w v).l 0 = b
  · exact mixedRight G hs ra bb uw wv uv g p d' q h k
  have l : (G.f w v).l 0 = 7 - b := by unfold Blue at *; omega
  have H := tri G uw wv uv 0 0 s (by unfold Fits; grind)
  rw [g,l,k] at H
  have := H.2 (br bb) rfl bb
  unfold Blue at bb
  omega

private theorem sameColour (xy : x ≠ y) (s : I) :
    Red ((G.f x y).l 0) ↔ Red ((G.f x y).l s) := by
  by_cases hs : s = 0
  · rw [hs]
  constructor
  · exact fun ra ↦ ((G.f x y).range s).resolve_right (noNewBlue G hs xy ra)
  intro ra
  by_contra ne
  have bb := ((G.f x y).range 0).resolve_left ne
  generalize h : (G.f x y).l 0 = b at bb
  generalize k : (G.f x y).l s = a at ra
  obtain ⟨u,v,w,uw,_,_,_,sq,_⟩ := square G xy x s (7 - b) (.inr (br bb))
    (by rw [k]; rcases ra with rfl|rfl <;> rcases bb with rfl|rfl <;> decide)
  obtain ⟨p,_,q,_⟩ := blueLegs hs ra bb h k sq
  exact noNewBlue G hs uw (by rw [q]; exact rr ra) (by rw [p]; exact br bb)

/-- Changing a generic partial order coordinate cannot change the label. -/
theorem Generic.constant (xy : x ≠ y) (s : I) : (G.f x y).l s = (G.f x y).l 0 := by
  rcases (G.f x y).range 0 with ra|bb
  · generalize h : (G.f x y).l 0 = a at ra
    obtain ⟨u,v,w,uw,wv,_,_,⟨t,i,j,_,e,f⟩,_⟩ := square G xy x 0 (3 - a) (.inl (rr ra))
      (by rw [h]; rcases ra with rfl|rfl <;> decide)
    have A := (sameColour G uw i).mpr (by rw [e]; exact rr ra)
    have B := (sameColour G wv j).mpr (by rw [f]; exact rr ra)
    have C := (sameColour G xy s).mp (by rw [h]; exact ra)
    have p := (t 0 0 0 (by unfold Fits; grind)).1 A B (by rw [h]; exact ra)
    have q := (t 0 0 s (by unfold Fits; grind)).1 A B C
    omega
  apply (G.f x y).fixed _ _ _ bb
  exact ((G.f x y).range s).resolve_left fun ra ↦
    rb ((sameColour G xy s).mpr ra) bb rfl

/-- Even with a generic partial order available, finitely many vertex
classes and one ordered comparison per class pair do not suffice.
The comparisons need only have nested rows within each pair of classes. -/
theorem catalogOrdered [Nonempty X] {J : Type*} [Finite J]
    {N : Cslib.RelationAlgebra.AtomicNetwork ra79 X} (sat : N.Saturated)
    (G : Generic (sound.repOfNetwork sat))
    (c : X → J) (cmp : X → X → Bool)
    (nested : ∀ x y u v, c x = c y → c u = c v → cmp x u = cmp y v →
      cmp x v = cmp x u ∨ cmp y u = cmp y v)
    (rule : ∀ x y u v, x ≠ u → y ≠ v → c x = c y → c u = c v →
      cmp x u = cmp y v → (G.f x u).l 0 = (G.f y v).l 0) : False := by
  let R := sound.repOfNetwork sat
  obtain ⟨root⟩ := ‹Nonempty X›
  obtain ⟨x,y,u,v,_,_,_,xu,yv,e,xv,yu,bad⟩ :=
    blueCross R root (.inl rfl) (.inl rfl) (fun x y ↦ (c x,c y,cmp x y))
  simp only [Prod.mk.injEq] at e
  have law (x y : X) (xy : x ≠ y) : R.L x y = (G.f x y).l 0 :=
    (G.actual x y xy).symm.trans (G.constant xy _)
  have nxu : x ≠ u := by rintro rfl; rw [R.L_self] at xu; omega
  have nxv : x ≠ v := by rintro rfl; rw [R.L_self] at xv; omega
  have nyv : y ≠ v := by rintro rfl; rw [R.L_self] at yv; omega
  rcases nested x y u v e.1 e.2.1 e.2.2 with h|h
  · rw [law x v nxv,rule x x v u nxv nxu rfl e.2.1.symm h,← law x u nxu,xu] at xv
    omega
  exact bad ((law y u yu).trans ((rule y y u v yu nyv rfl e.2.1 h).trans
    ((law y v nyv).symm.trans yv)))

end RACatalog.S0N2.RA79.Poset
