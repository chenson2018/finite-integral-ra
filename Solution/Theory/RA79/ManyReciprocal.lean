/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Solution.Theory.RA79.ReciprocalEnd
public import Solution.Theory.RA79.ManyVariable
public import Solution.Theory.RA79.ManyCycle

/-! # Opposite asymmetric contacts give arbitrarily many simultaneous roots -/

@[expose] public section
namespace RACatalog.S0N2.RA79.PageCover
open Filter Deletion Vertex
variable {X : Type*} {M : code.Rep X} {x y m p u : Probe M} {b : ℕ}

namespace Probe

namespace Reciprocal

/-- Under asymmetry a fresh probe cannot meet both supports. -/
private theorem separate (nr : ¬ ManyRootExtension M) (fx : x.Fresh) (fy : y.Fresh)
    (xy : Red (x.L y)) (yx : ¬ Red (y.L x)) (fm : m.Fresh)
    (mx : Red (m.L x)) (my : Red (m.L y)) : False := by
  have h := x.tests.realize fx (y.tests.hit.mp xy)
  have g := y.tests.realize (Q := fun t ↦ ¬ x.support t) fy (neg (mt x.tests.hit.mpr yx))
  apply nr (h.manyShared g _)
  intro F
  obtain ⟨i,o,a,b⟩ := ((fm.escapes F).and ((x.tests.hit.mp mx).and (y.tests.hit.mp my))).exists
  exact ⟨_,o,a,b⟩

/-- Choose a second low probe in the first low support, with the sign from y to m. -/
theorem Return.manySecondLow (r : Return x y m b) (nr : ¬ ManyRootExtension M)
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
  -- Choose the outside witness separately at each high sample, so
  -- both low points lie in the same signed neighbourhood.
  have ch : ∀ᶠ i in U X, ∃ t, ¬ y.support t ∧ M.L (y.val i) t = y.L m := by
    apply (fy.escapes small.toFinset).mono
    intro i o
    have ext : External M y.support (y.val i) :=
      by_contra fun n ↦ o (small.mem_toFinset.mpr n)
    exact ext _ ym
  obtain ⟨t,th⟩ := select y ch
  choose v ev lv using fun i ↦ extreme M ym (br k) (y.val i) (insert (t.val i) i)
  let p : Probe M := ⟨v⟩
  have low : Far p (7 - b) := fun F ↦ (large F).mono fun i f t s ↦
    lv i t (Finset.mem_insert_of_mem (f s))
  have pm : ¬ Red (p.L m) := by
    intro c
    obtain ⟨j,f,a⟩ := ((labels y m).and (m.tests.hit.mp c)).exists
    exact miss f (ev j) a
  have py : ¬ Red (p.L y) := by
    intro c
    have no : ¬ Red (p.L x) := fun a ↦ separate nr fx fy xy yx (low.fresh (br k)) a c
    obtain ⟨j,⟨ty,eq⟩,f,px⟩ := (th.and ((labels y m).and (x.tests.observes p))).exists
    have tp := (lv j _ (Finset.mem_insert_self _ _)).resolve_left (comparable M ym eq (ev j))
    exact h.order ty (miss f eq) (mt px.mp no) (miss f (ev j)) ((flip M (br k) tp).trans (bd k))
  have px := (r.cover p).resolve_right (not_or.mpr ⟨py,pm⟩)
  choose u yu up using fun i ↦ middle M k (show Red (M.L (y.val i) (v i)) by rwa [ev])
  exact ⟨p,⟨u⟩,⟨k,low,r.high,Eventually.of_forall fun i ↦
    reverseRed M ((ev i).symm ▸ ym),Eventually.of_forall yu,Eventually.of_forall up⟩,
    Eventually.of_forall ev,px,py,pm⟩

/-- The strict cycle obstruction forces both middle probes and y to be mutually red. -/
theorem Return.manyMutual (r : Return x y m b) (s : Return p y u b)
    (nr : ¬ ManyRootExtension M) (xy : Red (x.L y)) (yx : ¬ Red (y.L x))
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
    have xp : ¬ Red (x.L p) := fun a ↦ yx (backMany nr fy fp xy a c)
    exact manyCycle nr k xy c px yx' ((r.high.ext k).label py)
      ((s.low.ext (br k)).label xp) r.diag (freshBlue fp) r.low r.high (.inl s.low)
  have yu := s.square ((s.low.ext (br k)).label yp)
  obtain ⟨_,h⟩ := r.realize
  have uy : Red (u.L y) := by
    by_contra n
    have um : ¬ Red (u.L m) := fun a ↦ n (backMany nr s.fresh r.fresh yu ym a)
    have xu : ¬ Red (x.L u) := fun a ↦ yx (backMany nr fy s.fresh xy a yu)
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
    exact manyCycle nr k xy yu ((r.cover u).resolve_right (not_or.mpr ⟨n,um⟩))
      yx' ((r.high.ext k).label n) xu' r.diag (freshBlue s.fresh)
      r.low r.high (.inr s.first)
  have um : Red (u.L m) := by
    by_contra n
    have ux : ¬ Red (u.L x) := fun g ↦ separate nr fx fy xy yx s.fresh g uy
    obtain ⟨_,a,c,d,e,f⟩ := (s.second.and ((x.tests.observes u).and
      ((m.tests.observes u).and ((y.tests.observes p).and (m.tests.observes p))))).exists
    exact h.order (mt e.mp py) (mt f.mp pm) (mt c.mp ux)
      (mt d.mp n) a
  exact ⟨yu,uy,um,backMany nr r.fresh fy um uy my⟩

/-- A red path from u back to y has a middle point in both low supports.
The two orders of sampling then force opposite signs for the same contact. -/
theorem Return.manyBend (r : Return x y m b) (s : Return p y u b)
    (nr : ¬ ManyRootExtension M) (xy : Red (x.L y))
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
    have fz : z.Fresh := by
      intro t
      apply neg
      intro fixed
      apply ny
      apply y.tests.hit.mpr
      have hit : y.support t := (zy.and fixed).mono fun _ e ↦ (e.2 ▸ e.1).symm ▸ ym
      exact fixed.mono fun _ e ↦ e.symm ▸ hit
    exact separate nr fp fx px miss fz zp zx
  have xz := backMany nr fx fp zx zp xp
  exact diff ((late ym jp xy xp).1.symm.trans (late ym zy xz xy).2)

theorem Return.manyImpossible (r : Return x y m b) (nr : ¬ ManyRootExtension M)
    (xy : Red (x.L y)) (yx : ¬ Red (y.L x)) : False := by
  have k := r.blue
  have fx := r.low.fresh (br k)
  have fy := r.high.fresh k
  have yx' := (r.low.ext (br k)).label yx
  have ym := r.square yx'
  have xm : ¬ Red (x.L m) := fun a ↦ yx (backMany nr fy r.fresh xy a ym)
  have mx : ¬ Red (m.L x) := by
    intro a
    have my : ¬ Red (m.L y) := by
      intro c
      exact separate nr fx fy xy yx r.fresh a c
    have xm' : x.L m = 7 - b := by
      obtain ⟨i,g,h⟩ := ((labels x m).and (labels x x)).exists
      obtain ⟨_,l,f,e⟩ := (g.and (r.second.and h)).exists
      have xx := (r.low.ext (br k)).label (fun a ↦ rb a (freshBlue fx) rfl)
      have down := (flip M (br k) (e.trans xx)).trans (bd k)
      have up := step M k f down (fun a ↦ xm (l ▸ reverseRed M a))
      exact l.symm.trans (flip M k up)
    exact manyCycle nr k xy ym a yx' ((r.high.ext k).label my) xm' r.diag (freshBlue r.fresh)
      r.low r.high (.inr r.first)
  have my := ((r.cover m).resolve_left mx).resolve_right fun a ↦ rb a (freshBlue r.fresh) rfl
  obtain ⟨p,u,s,jp,px,py,pm⟩ := r.manySecondLow nr xy yx ym
  obtain ⟨yu,uy,um,mu⟩ := r.manyMutual s nr xy yx ym my xm px py pm
  exact r.manyBend s nr xy ym px jp yu uy um mu

end Reciprocal
end Probe

namespace Vertex
open Probe Probe.Reciprocal

/-- Sampling the high point after the low point gives a simultaneous red edge.
Its blue return contradicts the asymmetric contact of the two supports. -/
theorem noManyOpposite (nr : ¬ ManyRootExtension M) : ¬ OppositeAsymmetry M := by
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
  apply r.manyImpossible nr (c.hit.mpr (Eventually.of_forall q))
  intro g
  obtain ⟨i,v⟩ := (a.hit.mp g).exists
  exact n i v

end Vertex
end RACatalog.S0N2.RA79.PageCover
