/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Solution.Theory.RA79.ProbeContacts
public import Solution.Theory.RA79.StrictCycle
public import Solution.Theory.RA79.EndPattern

/-! # Excluding asymmetric contacts between opposite ends -/

@[expose] public section
namespace RACatalog.S0N2.RA79.PageCover
open Filter Deletion Vertex
variable {X : Type*} {M : code.Rep X} {x y m p u : Probe M} {b : ℕ}

namespace Probe

namespace Reciprocal

theorem freshBlue (f : x.Fresh) : Blue (x.L x) := by
  obtain ⟨i,h⟩ := (labels x x).exists
  obtain ⟨j,e,n⟩ := (h.and (f (x.val i))).exists
  have nz := mt (M.eq_zero_iff _ _).mp (Ne.symm n)
  have lt : M.L (x.val i) (x.val j) < 5 := M.lt _ _
  have miss : ¬ Red (x.L x) := by
    intro r
    have := (cycle r r r).1
    unfold Red at r
    omega
  unfold Red at miss
  unfold Blue
  omega

theorem disjoint (nr : ¬ RootInExtension M) (fx : x.Fresh) (fy : y.Fresh)
    (xy : Red (x.L y)) (yx : ¬ Red (y.L x)) {v : X}
    (hx : x.support v) (hy : y.support v) : False := by
  have h := x.tests.realize fx (y.tests.hit.mp xy)
  have g := y.tests.realize (Q := fun t ↦ ¬ x.support t) fy (neg (mt x.tests.hit.mpr yx))
  exact nr (AnchoredHalf.extension (h.sharedRoot g hx hy))

theorem limit (f : x.Fresh) : Limit M x.support := by
  intro F
  obtain ⟨i,h⟩ := (x.tests.sample f F).exists
  exact ⟨_,h⟩

noncomputable def point (f : x.Fresh) : Vertex M := ⟨x.support,limit f⟩

def Far (x : Probe M) (b : ℕ) :=
  ∀ F : Finset X, ∀ᶠ i in U X, ∀ t ∈ F, Red (M.L t (x.val i)) ∨ M.L t (x.val i) = b

theorem Far.fresh (k : Blue b) (e : Far x b) : x.Fresh := by
  intro t
  apply (e {t}).mono
  intro i h eq
  have := h _ (Finset.mem_singleton.mpr eq)
  rw [M.L_self] at this
  unfold Red at this
  unfold Blue at k
  omega

theorem Far.ext (k : Blue b) (e : Far x b) : x.Extreme (point (e.fresh k)) b := by
  intro F
  apply ((e F).and (x.tests.sample (e.fresh k) F)).mono
  exact fun _ h ↦ ⟨h.2.1,fun t s ↦ ⟨h.2.2 t s,h.1 t s⟩⟩

/-- Two opposite extremes with a simultaneous blue return through a middle probe. -/
structure Return (x y m : Probe M) (b : ℕ) : Prop where
  blue : Blue b
  low : Far x (7 - b)
  high : Far y b
  edge : ∀ᶠ i in U X, Red (M.L (x.val i) (y.val i))
  first : y.Joint m b
  second : m.Joint x b

namespace Return
variable (r : Return x y m b)
include r

theorem fresh : m.Fresh := by
  intro t
  apply (r.second.and (r.low {t})).mono
  intro i h eq
  have e := h.2 t (Finset.mem_singleton_self _)
  rw [← eq,h.1] at e
  have := r.blue
  unfold Blue at this
  unfold Red at e
  omega

theorem realize : ∃ d, EndReturn (point (r.low.fresh (br r.blue)))
    (point (r.high.fresh r.blue)) (point r.fresh) b d := by
  have l : ∃ d : Fin 5, ∀ᶠ i in U X, M.L (x.val i) (y.val i) = d.val :=
    Ultrafilter.eventually_exists_iff.mp (Eventually.of_forall fun i ↦ ⟨⟨_,M.lt _ _⟩,rfl⟩)
  obtain ⟨d,h⟩ := l
  obtain ⟨_,e,f⟩ := (h.and r.edge).exists
  refine ⟨_,r.blue,e ▸ f,fun F ↦ ?_⟩
  obtain ⟨i,l,g,t,v,s,w⟩ := (((r.low.ext (br r.blue)) F).and (((r.high.ext r.blue) F).and
    ((m.tests.sample r.fresh F).and (h.and (r.first.and r.second))))).exists
  exact ⟨_,l.1,_,g.1,_,t.1,v,s,w,l.2,g.2,t.2⟩

theorem cover (z : Probe M) : Red (z.L x) ∨ Red (z.L y) ∨ Red (z.L m) := by
  obtain ⟨_,h⟩ := r.realize
  obtain ⟨i,l,g,t⟩ := ((x.tests.observes z).and
    ((y.tests.observes z).and (m.tests.observes z))).exists
  exact (h.cover (z.val i)).imp l.mp (Or.imp g.mp t.mp)

theorem diag : y.L y = b := by
  have e := r.high.ext r.blue
  exact e.label fun h ↦ rb h (freshBlue e.fresh) rfl

theorem square (yx : y.L x = 7 - b) : Red (y.L m) := by
  by_contra miss
  obtain ⟨i,h,g,t⟩ := ((labels y x).and ((labels y y).and (labels y m))).exists
  obtain ⟨_,e,f,l,v,w⟩ := (h.and (g.and (t.and (r.first.and r.second)))).exists
  exact tri r.blue (step M r.blue (f.trans r.diag) v (by rwa [l])) w
    ((flip M (br r.blue) (e.trans yx)).trans (bd r.blue))

end Return

theorem select (s : Probe M) {P : Finset X → X → Prop}
    (h : ∀ᶠ i in U X, ∃ v, P i v) : ∃ t : Probe M, ∀ᶠ i in U X, P i (t.val i) := by
  classical
  refine ⟨⟨fun i ↦ if e : ∃ v, P i v then e.choose else s.val i⟩,h.mono fun i e ↦ ?_⟩
  dsimp only
  rw [dite_eq_left e]
  exact e.choose_spec

/-- Choose a second low probe in the first low support, with the sign from y to m. -/
theorem Return.secondLow (r : Return x y m b) (nr : ¬ RootInExtension M)
    (xy : Red (x.L y)) (yx : ¬ Red (y.L x)) (ym : Red (y.L m)) :
    ∃ p u : Probe M, Return p y u b ∧ y.Joint p (y.L m) ∧
      Red (p.L x) ∧ ¬ Red (p.L y) ∧ ¬ Red (p.L m) := by
  classical
  have k := r.blue
  have fy := r.high.fresh k
  have fx := r.low.fresh (br k)
  obtain ⟨_,h⟩ := r.realize
  have miss {v w : X} (f : ∀ᶠ j in U X, M.L v (m.val j) = y.L m)
      (e : M.L v w = y.L m) : ¬ m.support w := by
    intro g
    obtain ⟨_,a,c⟩ := (f.and g).exists
    exact comparable M ym e a c
  have small := (limit fy).finiteExceptions
  obtain ⟨i,o,g⟩ := ((fy.escapes small.toFinset).and (labels y m)).exists
  have ext : External M y.support (y.val i) :=
    by_contra fun n ↦ o (small.mem_toFinset.mpr n)
  obtain ⟨t,ty,e⟩ := ext _ ym
  have tm := miss g e
  have lower {v w : X} (vy : ¬ y.support v) (vm : ¬ m.support v)
      (wm : ¬ m.support w) (wv : M.L w v = b) : ¬ y.support w :=
    fun wy ↦ h.order vy vm (fun wx ↦ disjoint nr fx fy xy yx wx wy) wm wv
  have ch : ∀ᶠ i in U X, ∃ v, M.L (y.val i) v = y.L m ∧ M.L t v = 7 - b :=
    (fy t).mono fun _ n ↦ bracket M ym (br k) n
  obtain ⟨q,qh⟩ := select y ch
  choose v ev lv using fun i ↦ extreme M ym (br k) (y.val i) (insert (q.val i) i)
  let p : Probe M := ⟨v⟩
  have low : Far p (7 - b) := fun F ↦ (large F).mono fun i f t s ↦
    lv i t (Finset.mem_insert_of_mem (f s))
  have pm : ¬ Red (p.L m) := by
    intro c
    obtain ⟨j,f,a⟩ := ((labels y m).and (m.tests.hit.mp c)).exists
    exact miss f (ev j) a
  have py : ¬ Red (p.L y) := by
    intro c
    obtain ⟨j,⟨eq,tq⟩,f,a⟩ := (qh.and ((labels y m).and (y.tests.hit.mp c))).exists
    have qm := miss f eq
    have qy := lower ty tm qm ((flip M (br k) tq).trans (bd k))
    have qp := (lv j _ (Finset.mem_insert_self _ _)).resolve_left (comparable M ym eq (ev j))
    exact lower qy qm (miss f (ev j)) ((flip M (br k) qp).trans (bd k)) a
  have px := (r.cover p).resolve_right (not_or.mpr ⟨py,pm⟩)
  choose u yu up using fun i ↦ middle M k (show Red (M.L (y.val i) (v i)) by rwa [ev])
  exact ⟨p,⟨u⟩,⟨k,low,r.high,Eventually.of_forall fun i ↦
    reverseRed M ((ev i).symm ▸ ym),Eventually.of_forall yu,Eventually.of_forall up⟩,
    Eventually.of_forall ev,px,py,pm⟩

/-- The strict cycle obstruction forces both middle probes and y to be mutually red. -/
theorem Return.mutual (r : Return x y m b) (s : Return p y u b)
    (nr : ¬ RootInExtension M) (xy : Red (x.L y)) (yx : ¬ Red (y.L x))
    (ym : Red (y.L m)) (my : Red (m.L y)) (xm : ¬ Red (x.L m))
    (px : Red (p.L x)) (py : ¬ Red (p.L y)) (pm : ¬ Red (p.L m)) :
    Red (y.L u) ∧ Red (u.L y) ∧ Red (u.L m) ∧ Red (m.L u) := by
  have k := r.blue
  have fx := r.low.fresh (br k)
  have fy := r.high.fresh k
  have fp := s.low.fresh (br k)
  have yx' := (r.low.ext (br k)).label yx
  have yp : ¬ Red (y.L p) := by
    intro c
    have xp : ¬ Red (x.L p) := fun a ↦ yx (back nr fy fp xy a c)
    exact strictCycle nr k xy c px yx' ((r.high.ext k).label py)
      ((s.low.ext (br k)).label xp) r.diag (freshBlue fp)
  have yu := s.square ((s.low.ext (br k)).label yp)
  obtain ⟨_,h⟩ := r.realize
  have uy : Red (u.L y) := by
    by_contra n
    have um : ¬ Red (u.L m) := fun a ↦ n (back nr s.fresh r.fresh yu ym a)
    have xu : ¬ Red (x.L u) := fun a ↦ yx (back nr fy s.fresh xy a yu)
    have xu' : x.L u = 7 - b := by
      obtain ⟨i,l,f,g⟩ := ((labels x u).and
        ((x.tests.observes x).and (m.tests.observes x))).exists
      obtain ⟨j,e,t,v,w⟩ := (l.and ((y.tests.observes u).and
        ((m.tests.observes u).and (s.fresh (x.val i))))).exists
      have ne := h.order (mt t.mp n) (mt v.mp um)
        (mt f.mp (fun a ↦ rb a (freshBlue fx) rfl)) (mt g.mp xm)
      have nz := mt (M.eq_zero_iff _ _).mp (Ne.symm w)
      have lt : M.L (x.val i) (u.val j) < 5 := M.lt _ _
      unfold Red at xu
      unfold Blue at k
      omega
    exact strictCycle nr k xy yu ((r.cover u).resolve_right (not_or.mpr ⟨n,um⟩))
      yx' ((r.high.ext k).label n) xu' r.diag (freshBlue s.fresh)
  have um : Red (u.L m) := by
    by_contra n
    obtain ⟨_,a,c,d,e,f⟩ := (s.second.and ((y.tests.hit.mp uy).and
      ((m.tests.observes u).and ((y.tests.observes p).and (m.tests.observes p))))).exists
    exact h.order (mt e.mp py) (mt f.mp pm) (fun g ↦ disjoint nr fx fy xy yx g c)
      (mt d.mp n) a
  exact ⟨yu,uy,um,back nr r.fresh fy um uy my⟩

/-- A red path from u back to y has a middle point in both low supports.
The two orders of sampling then force opposite signs for the same contact. -/
theorem Return.bend (r : Return x y m b) (s : Return p y u b)
    (nr : ¬ RootInExtension M) (xy : Red (x.L y))
    (ym : Red (y.L m)) (px : Red (p.L x)) (jp : y.Joint p (y.L m))
    (yu : Red (y.L u)) (uy : Red (u.L y)) (um : Red (u.L m)) (mu : Red (m.L u)) :
    False := by
  have k := r.blue
  have fx := r.low.fresh (br k)
  have fp := s.low.fresh (br k)
  have path : ∀ᶠ i in U X, ∃ v, M.L (u.val i) v = y.L m ∧ M.L v (y.val i) = y.L m := by
    apply s.first.mono
    intro i e
    refine redPath M ym ?_ (fun g ↦ rb ym (br k) (g.symm.trans (flip M k e)))
    intro eq
    have := (M.eq_zero_iff _ _).mpr eq.symm
    unfold Blue at k
    omega
  obtain ⟨z,h⟩ := select u path
  have uz : u.Joint z (y.L m) := h.mono fun _ t ↦ t.1
  have zy : z.Joint y (y.L m) := h.mono fun _ t ↦ t.2
  have diff : y.L m ≠ 3 - y.L m := by unfold Red at ym; omega
  have ny : ¬ Red (z.L y) := fun a ↦
    diff ((cycle uy um ym).2.trans (early ym uz uy a).1)
  have nu : ¬ Red (z.L u) := fun a ↦
    diff ((early ym zy a yu).2.symm.trans (cycle ym yu mu).1)
  have nm : ¬ Red (z.L m) := fun a ↦
    diff ((early ym uz um a).2.symm.trans (early ym zy a ym).1)
  have zx := (r.cover z).resolve_right (not_or.mpr ⟨ny,nm⟩)
  have zp := (s.cover z).resolve_right (not_or.mpr ⟨ny,nu⟩)
  have xp : Red (x.L p) := by
    by_contra miss
    obtain ⟨_,a,c⟩ := ((p.tests.hit.mp zp).and (x.tests.hit.mp zx)).exists
    exact disjoint nr fp fx px miss a c
  have xz := back nr fx fp zx zp xp
  exact diff ((late ym jp xy xp).1.symm.trans (late ym zy xz xy).2)

theorem Return.impossible (r : Return x y m b) (nr : ¬ RootInExtension M)
    (xy : Red (x.L y)) (yx : ¬ Red (y.L x)) : False := by
  have k := r.blue
  have fx := r.low.fresh (br k)
  have fy := r.high.fresh k
  have yx' := (r.low.ext (br k)).label yx
  have ym := r.square yx'
  have xm : ¬ Red (x.L m) := fun a ↦ yx (back nr fy r.fresh xy a ym)
  have mx : ¬ Red (m.L x) := by
    intro a
    have my : ¬ Red (m.L y) := by
      intro c
      obtain ⟨_,g,h⟩ := ((x.tests.hit.mp a).and (y.tests.hit.mp c)).exists
      exact disjoint nr fx fy xy yx g h
    have xm' : x.L m = 7 - b := by
      obtain ⟨i,g,h⟩ := ((labels x m).and (labels x x)).exists
      obtain ⟨_,l,f,e⟩ := (g.and (r.second.and h)).exists
      have xx := (r.low.ext (br k)).label (fun a ↦ rb a (freshBlue fx) rfl)
      have down := (flip M (br k) (e.trans xx)).trans (bd k)
      have up := step M k f down (fun a ↦ xm (l ▸ reverseRed M a))
      exact l.symm.trans (flip M k up)
    exact strictCycle nr k xy ym a yx' ((r.high.ext k).label my) xm' r.diag (freshBlue r.fresh)
  have my := ((r.cover m).resolve_left mx).resolve_right fun a ↦ rb a (freshBlue r.fresh) rfl
  obtain ⟨p,u,s,jp,px,py,pm⟩ := r.secondLow nr xy yx ym
  obtain ⟨yu,uy,um,mu⟩ := r.mutual s nr xy yx ym my xm px py pm
  exact r.bend s nr xy ym px jp yu uy um mu

end Reciprocal
end Probe

namespace Vertex
open Probe Probe.Reciprocal

/-- Sampling the high point after the low point gives a simultaneous red edge.
Its blue return contradicts the asymmetric contact of the two supports. -/
theorem noOppositeAsymmetry (nr : ¬ RootInExtension M) : ¬ OppositeAsymmetry M := by
  classical
  rintro ⟨P,Q,b,k,l,h⟩
  choose x _ q tx low using l
  choose y _ n ty high using fun F ↦ h (insert (x F) F)
  have e (F) := (ty F _ (Finset.mem_insert_self _ _)).mp (q F)
  choose m ym mx using fun F ↦ middle M k (reverseRed M (e F))
  let s : Probe M := ⟨x⟩
  let t : Probe M := ⟨y⟩
  have r : Reciprocal.Return s t ⟨m⟩ b :=
    ⟨k,fun F ↦ (large F).mono fun i f v a ↦ low i v (f a),
      fun F ↦ (large F).mono fun i f v a ↦ high i v (Finset.mem_insert_of_mem (f a)),
      Eventually.of_forall e,Eventually.of_forall ym,Eventually.of_forall mx⟩
  have a : s.Tests P := fun v ↦ (large {v}).mono fun i f ↦
    tx i v (f (Finset.mem_singleton_self _))
  have c : t.Tests Q := fun v ↦ (large {v}).mono fun i f ↦
    ty i v (Finset.mem_insert_of_mem (f (Finset.mem_singleton_self _)))
  apply r.impossible nr (c.hit.mpr (Eventually.of_forall q))
  intro g
  obtain ⟨i,v⟩ := (a.hit.mp g).exists
  exact n i v

end Vertex
end RACatalog.S0N2.RA79.PageCover
