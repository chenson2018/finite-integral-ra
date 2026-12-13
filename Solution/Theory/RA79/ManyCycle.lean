/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Solution.Theory.RA79.ReciprocalEnd
public import Solution.Theory.RA79.ManyVariable

/-! # A strict cycle at opposite extremes forces arbitrarily many simultaneous roots -/

@[expose] public section
namespace RACatalog.S0N2.RA79.PageCover.Probe
open Filter Deletion Reciprocal
universe u
variable {X : Type u} {M : code.Rep X} {x y m p q v w z : Probe M} {b : ℕ}

namespace ManyCycle

theorem exclude (nr : ¬ ManyRootExtension M) (f : p.Fresh)
    (xy : Red (x.L y)) (yx : ¬ Red (y.L x))
    (xp : Red (x.L p)) (yp : Red (y.L p)) : False :=
  manyBack nr (U X) x.val y.val p.val (p.tests.hit.mp xp) (p.tests.hit.mp yp)
    (y.tests.hit.mp xy) ((labels y x).mono fun _ e ↦ e.mono fun _ a ↦ by rwa [a])
    (Eventually.of_forall fun i ↦ (f (p.val i)).mono fun _ n ↦ Ne.symm n)

theorem above (k : Blue b) (h : Far y b) (l : y.Joint p b) : p.Fresh := by
  intro t
  apply (l.and (h {t})).mono
  intro i e eq
  have a := e.2 _ (Finset.mem_singleton_self _)
  rw [← eq,flip M k e.1] at a
  unfold Red at a
  unfold Blue at k
  omega

theorem down (k : Blue b) {a c : X} (h : M.L a c = 7 - b) : M.L c a = b :=
  (flip M (br k) h).trans (bd k)

structure Data (x y m : Probe M) (b : ℕ) : Prop where
  nr : ¬ ManyRootExtension M
  blue : Blue b
  xy : Red (x.L y)
  ym : Red (y.L m)
  mx : Red (m.L x)
  yx : y.L x = 7 - b
  my : m.L y = b
  xm : x.L m = 7 - b
  yy : y.L y = b
  low : Far x (7 - b)
  high : Far y b

namespace Data
variable (D : Data x y m b)
include D

theorem nyx : ¬ Red (y.L x) := fun h ↦ rb h (br D.blue) D.yx
theorem nmy : ¬ Red (m.L y) := fun h ↦ rb h D.blue D.my
theorem nxm : ¬ Red (x.L m) := fun h ↦ rb h (br D.blue) D.xm

/-- An upper witness cannot meet the third chain if the lower witness
lies below the first and the upper one lies above the second. -/
theorem cross (fq : q.Fresh) (yq : y.Joint q b) (qv : q.Joint v b)
    (xv : x.L v = 7 - b) (mq : Red (m.L q)) : False := by
  have xq := exclude D.nr fq D.mx D.nxm mq
  have yq' : ¬ Red (y.L q) := fun r ↦ exclude D.nr fq D.ym D.nmy r mq
  obtain ⟨i,a,c,d⟩ := ((labels y x).and ((labels y y).and (labels y q))).exists
  obtain ⟨j,e,f,g⟩ := (a.and ((labels x q).and (labels x v))).exists
  obtain ⟨_,l,n,o,r,s,t⟩ := (c.and (d.and (f.and (g.and (yq.and qv))))).exists
  have u := D.blue
  have h := step M u (l.trans D.yy) s (by rwa [n])
  exact tri u (step M u (down u (e.trans D.yx)) h (by rwa [o])) t (down u (r.trans xv))

theorem nextLow : ∃ p : Probe M, Far p (7 - b) ∧ Red (m.L p) ∧
    y.Joint p (y.L m) ∧ p.L m = 7 - b := by
  choose a sign far using fun i ↦ extreme M D.ym (br D.blue) (y.val i) i
  let p : Probe M := ⟨a⟩
  have fp : Far p (7 - b) := fun F ↦ (large F).mono fun i h t s ↦ far i t (h s)
  have fresh := fp.fresh (br D.blue)
  choose c first last using fun i ↦ middle M D.blue
    (show Red (M.L (y.val i) (p.val i)) from (sign i).symm ▸ D.ym)
  let q : Probe M := ⟨c⟩
  have yq : y.Joint q b := Eventually.of_forall first
  have fq := above D.blue D.high yq
  have mp : Red (m.L p) := by
    by_contra n
    have mq : Red (m.L q) := by
      obtain ⟨_,a,c,d⟩ := ((labels m p).and ((labels m y).and (labels m q))).exists
      obtain ⟨_,s,t,l,r,e⟩ := (a.and (c.and (d.and (yq.and (Eventually.of_forall last))))).exists
      exact l ▸ diagonal M D.blue (t.trans D.my) r e
        (down D.blue (s.trans ((fp.ext (br D.blue)).label n)))
    have xp : ¬ Red (x.L p) := by
      intro xp
      have yp := exclude D.nr fresh D.xy D.nyx xp
      obtain ⟨_,a,c,d⟩ := ((labels y p).and ((labels y y).and (labels y q))).exists
      obtain ⟨_,s,t,l,r,e⟩ := (a.and (c.and (d.and (yq.and (Eventually.of_forall last))))).exists
      have yq' : Red (y.L q) := by
        by_contra miss
        exact tri D.blue (step M D.blue (t.trans D.yy) r (by rwa [l])) e
          (down D.blue (s.trans ((fp.ext (br D.blue)).label yp)))
      exact exclude D.nr fq D.ym D.nmy yq' mq
    exact D.cross fq yq (Eventually.of_forall last) ((fp.ext (br D.blue)).label xp) mq
  have pm : ¬ Red (p.L m) := by
    intro h
    have := (early D.ym (show y.Joint p (y.L m) from Eventually.of_forall sign) D.ym h).1
    have := D.ym
    unfold Red at *
    omega
  have px := (D.low.ext (br D.blue)).label (exclude D.nr (D.low.fresh (br D.blue)) mp pm D.mx)
  refine ⟨p,fp,mp,Eventually.of_forall sign,?_⟩
  obtain ⟨_,_,_,a,c,d⟩ := triple p x m
  exact c.symm.trans (step M (br D.blue) (a.trans px) (d.trans D.xm) (by rwa [c]))

/-- A fresh lower witness must miss the middle chain. A later low sample
would otherwise root the changing comparisons. -/
theorem rising (mm : m.L m = b) : False := by
  obtain ⟨p,fp,mp,jp,pm⟩ := D.nextLow
  obtain ⟨i,im,iy⟩ := ((labels m m).and (labels m y)).exists
  have k := D.blue
  have ch : ∀ᶠ j in U X, ∃ t, M.L (y.val j) t = y.L m ∧ M.L (m.val i) t = 7 - b :=
    ((D.high.fresh k) (m.val i)).mono fun _ n ↦ bracket M D.ym (br k) n
  obtain ⟨v,h⟩ := select y ch
  have vm : v.L m = b := by
    obtain ⟨_,⟨e,a⟩,c,d⟩ := (h.and ((labels v m).and (labels y m))).exists
    obtain ⟨_,g,l,s⟩ := (c.and (d.and im)).exists
    exact g.symm.trans (step M k (down k a) (s.trans mm) (comparable M D.ym e l))
  have vp : Red (v.L p) := by
    by_contra n
    exact Probe.blue (br k) ((fp.ext (br k)).label n) pm (vm.trans (bd k).symm)
  have mv : ¬ Red (m.L v) := fun r ↦ exclude D.nr (fp.fresh (br k)) r
    (fun e ↦ rb e k vm) mp vp
  have fqv : ∀ᶠ j in U X, ∃ t, M.L (y.val j) t = b ∧ M.L t (v.val j) = b :=
    h.mono fun _ e ↦ middle M k (e.1.symm ▸ D.ym)
  obtain ⟨q,g⟩ := select y fqv
  have yq : y.Joint q b := g.mono fun _ e ↦ e.1
  have qv : q.Joint v b := g.mono fun _ e ↦ e.2
  have fq := above k D.high yq
  have hit {s : Probe M} (l : ∀ᶠ j in U X, M.L (m.val i) (s.val j) = b)
      (e : s.L y = b) (n : ¬ Red (s.L v)) : Red (s.L q) := by
    by_contra miss
    obtain ⟨_,a,c,d,f⟩ := (l.and ((labels s y).and ((labels s q).and (labels s v)))).exists
    obtain ⟨_,o,r,t,⟨_,u⟩,w,z⟩ := (c.and (d.and (f.and (h.and g)))).exists
    exact tri k z (step M k (down k u) a (fun x ↦ n (t ▸ reverseRed M x)))
      (step M k (o.trans e) w (by rwa [r]))
  have mq := hit (im.mono fun _ e ↦ e.trans mm) D.my mv
  have yv : Red (y.L v) := by
    by_contra n
    exact exclude D.nr fq D.ym D.nmy (hit (iy.mono fun _ e ↦ e.trans D.my) D.yy n) mq
  have fv : v.Fresh := by
    intro t
    by_contra a
    have eq := (neg a).mono fun _ e ↦ not_not.mp e
    obtain ⟨_,e,c⟩ := (eq.and (labels v p)).exists
    obtain ⟨_,d,l,s,u⟩ := (eq.and (c.and (jp.and h))).exists
    rw [← d] at e
    rw [e] at l
    exact comparable M D.ym u.1 s (l.symm ▸ vp)
  have xv : ¬ Red (x.L v) := fun a ↦ exclude D.nr fv D.xy D.nyx a yv
  obtain ⟨_,_,_,a,c,d⟩ := triple x v m
  apply D.cross fq yq qv _ mq
  exact a.symm.trans (step M (br k) (c.trans D.xm) (flip M k (d.trans vm)) (by rwa [a]))

/-- With two low probes the two auxiliary points are fresh by extremality. -/
theorem falling (low : Far m (7 - b)) (mm : m.L m = 7 - b) : False := by
  have k := D.blue
  choose a sign far using fun i ↦ extreme M (rr D.ym) k (m.val i) i
  let w : Probe M := ⟨a⟩
  have fw : Far w b := fun F ↦ (large F).mono fun i h t s ↦ far i t (h s)
  choose c first last using fun i ↦ middle M k
    (reverseRed M (show Red (M.L (m.val i) (w.val i)) from (sign i).symm ▸ rr D.ym))
  let v : Probe M := ⟨c⟩
  have fv := above (br k) low (p := v) (Eventually.of_forall fun i ↦ flip M k (last i))
  have yw : ¬ Red (y.L w) := by
    intro h
    have e := (late (rr D.ym) (show m.Joint w (3 - y.L m) from Eventually.of_forall sign)
      D.ym h).1
    have r := D.ym
    unfold Red at r
    omega
  have hit : Red (m.L v) ∨ Red (y.L v) := by
    by_contra! n
    obtain ⟨_,a,c,d⟩ := ((labels m y).and ((labels m m).and (labels m v))).exists
    obtain ⟨_,o,e,f⟩ := (a.and ((labels y w).and (labels y v))).exists
    obtain ⟨i,g,l,r,s⟩ := (c.and (d.and (e.and f))).exists
    exact tri k (o.trans D.my)
      (step M k (r.trans ((fw.ext k).label yw)) (first i) (by rw [s]; exact n.2))
      (step M k (last i) (down k (g.trans mm)) (fun h ↦ n.1 (l ▸ reverseRed M h)))
  have xv : ¬ Red (x.L v) := by
    intro h
    rcases hit with e|e
    · exact exclude D.nr fv D.mx D.nxm e h
    exact exclude D.nr fv D.xy D.nyx h e
  have bad (e : y.L v = b) : False := by
    obtain ⟨_,a,c⟩ := ((labels y x).and (labels y v)).exists
    obtain ⟨_,d,f,g⟩ := (a.and ((labels x v).and (labels x m))).exists
    obtain ⟨i,l,r,s⟩ := (c.and (f.and g)).exists
    exact tri k (step M k (down k (d.trans D.yx)) (l.trans e) (by rwa [r]))
      (last i) (down k (s.trans D.xm))
  have xw : Red (x.L w) := by
    by_contra n
    obtain ⟨_,a,c⟩ := ((labels y x).and (labels y w)).exists
    obtain ⟨_,d,f,g,h⟩ := (a.and ((labels x v).and ((labels x m).and (labels x w)))).exists
    obtain ⟨i,l,r,s,t⟩ := (c.and (f.and (g.and h))).exists
    have xx := step M k (down k (d.trans D.yx)) (l.trans ((fw.ext k).label yw)) (by rwa [t])
    exact tri k (step M k xx (first i) (by rwa [r])) (last i) (down k (s.trans D.xm))
  have mw : ¬ Red (m.L w) := fun e ↦ exclude D.nr (fw.fresh k) D.mx D.nxm e xw
  have mv : Red (m.L v) := by
    obtain ⟨_,a,c,d⟩ := ((labels m w).and ((labels m m).and (labels m v))).exists
    obtain ⟨i,g,l,r⟩ := (a.and (c.and d)).exists
    exact r ▸ diagonal M k (g.trans ((fw.ext k).label mw)) (first i) (last i)
      (down k (l.trans mm))
  apply bad
  obtain ⟨_,a,c⟩ := ((labels y w).and (labels y v)).exists
  obtain ⟨i,g,l⟩ := (a.and c).exists
  exact l.symm.trans (step M k (g.trans ((fw.ext k).label yw)) (first i)
    (fun e ↦ exclude D.nr fv D.ym D.nmy (l ▸ e) mv))

end Data
end ManyCycle

theorem manyCycle (nr : ¬ ManyRootExtension M) (k : Blue b) (xy : Red (x.L y))
    (ym : Red (y.L m)) (mx : Red (m.L x)) (yx : y.L x = 7 - b) (my : m.L y = b)
    (xm : x.L m = 7 - b) (yy : y.L y = b) (mm : Blue (m.L m))
    (low : Far x (7 - b)) (high : Far y b) (extra : Far m (7 - b) ∨ y.Joint m b) : False := by
  have D : ManyCycle.Data x y m b := ⟨nr,k,xy,ym,mx,yx,my,xm,yy,low,high⟩
  rcases extra with h|h
  · exact D.falling h ((h.ext (br k)).label fun a ↦ rb a mm rfl)
  apply D.rising
  obtain ⟨_,a,c⟩ := ((labels m y).and (labels m m)).exists
  obtain ⟨_,d,e,f⟩ := (a.and (c.and h)).exists
  exact e.symm.trans (step M k (d.trans my) f (fun a ↦ rb a mm e))

end RACatalog.S0N2.RA79.PageCover.Probe
