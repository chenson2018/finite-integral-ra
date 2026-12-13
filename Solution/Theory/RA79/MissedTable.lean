/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Solution.Theory.RA79.ProbeContacts
public import Solution.Theory.RA79.EndPattern

/-! # The ordered table when both ends miss the middle -/

@[expose] public section
namespace RACatalog.S0N2.RA79.PageCover.Probe
open Filter Deletion Vertex
variable {X : Type*} {M : code.Rep X}

structure MissedTable (x y m : Probe M) (b : ℕ) : Prop where
  blue : Blue b
  low : ∀ z, ∀ᶠ i in U X, Red (M.L z (x.val i)) ∨ M.L z (x.val i) = 7 - b
  high : ∀ z, ∀ᶠ i in U X, Red (M.L z (y.val i)) ∨ M.L z (y.val i) = b
  xx : x.L x = 7 - b
  yy : y.L y = b
  mm : m.L m = 7 - b
  xy : Red (x.L y)
  yx : Red (y.L x)
  my : Red (m.L y)
  ym : y.L m = b
  xm : x.L m = 7 - b
  mx : m.L x = 7 - b

variable {A B C : Vertex M} {b d : ℕ}

private theorem missedEnd (h : EndFrom M A.val (fun z ↦ ¬ C.val z) b) :
    ∃ x : Probe M, x.Extreme A b ∧ ∀ᶠ i in U X, ¬ A.val (x.val i) ∧ ¬ C.val (x.val i) := by
  choose x o c t k using h
  have e : Extreme (M := M) ⟨x⟩ A b := fun F ↦ (large F).mono fun i g ↦
    ⟨fun n ↦ o i (g n),fun z r ↦ ⟨t i z (g r),k i z (g r)⟩⟩
  exact ⟨⟨x⟩,e,(e.tests.force e.fresh (forcesNotOfNotFrom (noSelf A))).and
    (Eventually.of_forall c)⟩

private theorem missedLeaf (r : EndReturn A B C b d) (leaf : EndReturn.LeafSample A B C b)
    (l : EndFrom M A.val (fun z ↦ ¬ C.val z) (7 - b))
    (h : EndFrom M B.val (fun z ↦ ¬ C.val z) b) :
    ∃ x y m : Probe M, MissedTable x y m b := by
  obtain ⟨x,ex,ox⟩ := missedEnd l
  obtain ⟨y,ey,oy⟩ := missedEnd h
  choose w o bw t aw cw k using leaf
  let m : Probe M := ⟨w⟩
  have down {s : Probe M} (q : ∀ᶠ i in U X, ¬ A.val (s.val i) ∧ ¬ C.val (s.val i)) :
      s.L m = 7 - b := by
    obtain ⟨i,⟨a,c⟩,f⟩ := (q.and (labels s m)).exists
    obtain ⟨j,p,g⟩ := (f.and (large {s.val i})).exists
    have u := g (Finset.mem_singleton_self _)
    exact p.symm.trans ((k j _ u a).resolve_left (mt (t j _ u).mpr c))
  refine ⟨x,y,m,r.blue,fun z ↦ (ex {z}).mono fun _ v ↦ (v.2 z (Finset.mem_singleton_self _)).2,
    fun z ↦ (ey {z}).mono fun _ v ↦ (v.2 z (Finset.mem_singleton_self _)).2,
    ex.label (fun p ↦ noSelf A (ex.fromHit ex.tests p).fromSupport),
    ey.label (fun p ↦ noSelf B (ey.fromHit ey.tests p).fromSupport),
    down (Eventually.of_forall fun i ↦ ⟨aw i,cw i⟩),
    ey.tests.hit.mpr (ox.mono fun _ q ↦ ((r.cover _).resolve_left q.1).resolve_right q.2),
    ex.tests.hit.mpr (oy.mono fun _ q ↦ (r.cover _).resolve_right (not_or.mpr q)),
    ey.tests.hit.mpr (Eventually.of_forall bw),?_,down ox,ex.label ?_⟩
  · obtain ⟨i,⟨a,c⟩,f⟩ := (oy.and (labels y m)).exists
    obtain ⟨j,p,g⟩ := (f.and (large {y.val i})).exists
    have u := g (Finset.mem_singleton_self _)
    have n := mt (t j _ u).mpr c
    have ne : M.L (y.val i) (w j) ≠ 0 := fun e ↦
      o j (((M.eq_zero_iff _ _).mp e) ▸ u)
    have lt : M.L (y.val i) (w j) < 5 := M.lt _ _
    have v : M.L (y.val i) (w j) ≠ 7 - b := fun e ↦
      r.order a c (aw j) (cw j) ((flip M (br r.blue) e).trans (bd r.blue))
    apply p.symm.trans
    have := r.blue
    unfold Red at n
    change M.L (y.val i) (w j) = b
    omega
  intro p
  obtain ⟨i,a⟩ := (ex.tests.hit.mp p).exists
  exact aw i a

theorem missedTable (nr : ¬ ManyRootExtension M) (h : Vertex.MissedMiddle M) :
    ∃ (x y m : Probe M) (b : ℕ), MissedTable x y m b := by
  obtain ⟨A,B,C,b,d,r,e,x,y⟩ := h
  have no : ¬ From M C.val (fun z ↦ A.val z ∧ B.val z) :=
    fun v ↦ nr (manySuccessors v (x.meet e.1).fromSupport B.property)
  rcases r.leafSample no with p|p
  · obtain ⟨s,t,m,q⟩ := missedLeaf r p x y
    exact ⟨s,t,m,b,q⟩
  obtain ⟨s,t,m,q⟩ := missedLeaf r.reverse p (by rwa [bd r.blue]) x
  exact ⟨s,t,m,7 - b,q⟩

end RACatalog.S0N2.RA79.PageCover.Probe
