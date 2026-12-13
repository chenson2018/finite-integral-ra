/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Solution.Theory.RA79.ProbeContacts

/-! # Interpreting centred returns in the ordered table -/

@[expose] public section
namespace RACatalog.S0N2.RA79.PageCover.Probe
open Filter Deletion Vertex
variable {X : Type*} {M : code.Rep X} {s t u : Probe M} {A B C : Vertex M} {k : ℕ}

theorem direction (cover : ∀ z, A.val z ∨ B.val z ∨ C.val z)
    (y : t.Tests B.val) (z : u.Tests C.val) (f : s.Fresh)
    (a : Red (s.L t)) (b : Red (s.L u)) : s.L u = 3 - s.L t := by
  classical
  have small := A.property.finiteExceptions
  obtain ⟨i,o,h,g⟩ := ((f.escapes small.toFinset).and ((labels s t).and (labels s u))).exists
  have ext : External M A.val (s.val i) :=
    by_contra fun n ↦ o (small.mem_toFinset.mpr n)
  obtain ⟨v,av,e⟩ := ext _ a
  have bv : ¬ B.val v := by
    intro hv
    obtain ⟨_,p,q⟩ := (h.and (y v)).exists
    exact comparable M a e p (q.mp hv)
  have cv := ((cover v).resolve_left av).resolve_left bv
  obtain ⟨_,p,q⟩ := (g.and (z v)).exists
  exact p.symm.trans (cyc a e (p.symm ▸ b) (q.mp cv)).1

theorem Middle.up (m : u.Middle A B C k) (e : t.Tests B.val)
    (v : ¬ Red (s.L t)) (w : ¬ Red (s.L u)) : s.L u = k := by
  obtain ⟨i,h,l,n⟩ := ((labels s u).and ((e.observes s).and (m.tests.observes s))).exists
  obtain ⟨_,p,q⟩ := (h.and (m {s.val i})).exists
  exact p.symm.trans (q.up _ (Finset.mem_singleton_self _) (mt l.mp v) (mt n.mp w))

theorem Middle.down (m : u.Middle A B C k) (b : Blue k) (e : t.Tests A.val)
    (v : ¬ Red (s.L t)) (w : ¬ Red (s.L u)) : s.L u = 7 - k := by
  obtain ⟨i,h,l,n⟩ := ((labels s u).and ((e.observes s).and (m.tests.observes s))).exists
  obtain ⟨_,p,q⟩ := (h.and (m {s.val i})).exists
  exact p.symm.trans (flip M b (q.down _ (Finset.mem_singleton_self _) (mt l.mp v) (mt n.mp w)))

structure Node (s : Probe M) (A : Vertex M) (k : ℕ) : Prop where
  toExtreme : s.Extreme A k
  blue : Blue k
  back : ReflectsAt M A.val k

theorem Node.reflecting (n : s.Node A k) : s.Reflecting k := ⟨A,n.toExtreme,n.blue,n.back⟩

theorem Node.choose (a : A.EndAt k) (b : Blue k) (h : ReflectsAt M A.val k) :
    ∃ s, Node s A k := by
  choose x o t using a
  refine ⟨⟨x⟩,fun F ↦ (large F).mono fun i m ↦ ?_,b,h⟩
  exact ⟨fun n ↦ o i (m n),fun y r ↦ t i y (m r)⟩

theorem turn (nr : ¬ ManyRootExtension M) (p : LocalCentre A B C k)
    (y : t.Node B k) :
    ∃ s u : Probe M, s.Node A (7 - k) ∧ (table nr).Turn k s t u := by
  classical
  choose a o f w m l using p.sample
  let s : Probe M := ⟨a⟩
  let u : Probe M := ⟨w⟩
  have e : s.Extreme A (7 - k) := fun F ↦ (large F).mono fun i g ↦
    ⟨fun n ↦ o i (g n),fun x r ↦ f i x (g r)⟩
  have x : s.Node A (7 - k) := ⟨e,br p.blue,
    reflectsOfCover nr p.mid.centre.cover B.property C.property p.ends.1 p.inner⟩
  have z : u.Middle A B C k := fun F ↦ (large F).mono fun i h ↦ (m i).restrict h
  have miss : ¬ Red (u.L t) :=
    fun h ↦ p.miss (z.tests.realize z.fresh (y.toExtreme.tests.hit.mp h))
  refine ⟨s,u,x,p.blue,e.fresh,y.toExtreme.fresh,z.fresh,x.reflecting,y.reflecting,⟨A,B,C,z,p⟩,
    z.diag,fun _ ↦ y.toExtreme.label,
    fun h ↦ noSelf B (y.toExtreme.fromHit y.toExtreme.tests h).fromSupport,
    fun h ↦ noSelf A (e.fromHit e.tests h).fromSupport,e.hit z.tests p.inner,
    e.tests.hit.mpr ((z ∅).mono fun _ h ↦ h.centre),miss,
    fun h ↦ miss (reflect y.reflecting z.fresh h),?_,?_,fun _ ↦ z.up y.toExtreme.tests,
    fun _ ↦ z.down p.blue e.tests,?_,
    fun {_} ↦ direction p.mid.centre.cover y.toExtreme.tests z.tests⟩
  · intro q
    obtain ⟨i,g,h,j⟩ := ((e.tests.observes q).and
      ((y.toExtreme.tests.observes q).and (z.tests.observes q))).exists
    exact (p.mid.centre.cover (q.val i)).imp g.mp (Or.imp h.mp j.mp)
  · intro q r v j
    obtain ⟨i,ar,br,cr⟩ := ((e.tests.hit.mp r).and
      ((y.toExtreme.tests.hit.mp v).and (z.tests.hit.mp j))).exists
    exact p.mid.noThree _ ar br cr
  intro d r
  have bend (i : Finset X) : ∃ v, M.L (w i) v = d ∧ M.L v (a i) = d := by
    apply redPath M r
    · intro eq
      have h := (M.eq_zero_iff _ _).mpr eq
      have := l i
      have := p.blue
      unfold Blue at *
      omega
    exact fun g ↦ rb r p.blue (g.symm.trans (l i))
  choose v g h using bend
  exact ⟨⟨v⟩,Eventually.of_forall g,Eventually.of_forall h⟩

end RACatalog.S0N2.RA79.PageCover.Probe
