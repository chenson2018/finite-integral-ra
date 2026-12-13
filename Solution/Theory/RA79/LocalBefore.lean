/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Solution.Theory.RA79.ExtremeCentre

/-! # Predecessors of centred returns without global reflection -/

@[expose] public section
namespace RACatalog.S0N2.RA79.PageCover.Vertex
open Deletion Filter
variable {X : Type*} {M : code.Rep X} {I J A H B : Vertex M} {b : ℕ}

structure LocalCentre (I J A : Vertex M) (b : ℕ) extends Centred I J A b where
  ends : AcrossEnds I J b
  inner : EndForces M I.val A.val (7 - b)
  miss : ¬ A.Adj J

namespace LocalCentre
variable (p : LocalCentre I J A b) (q : LocalCentre I H B b) (nr : ¬ ManyRootExtension M)
include p

theorem sample (F : Finset X) :
    ∃ l ∉ F, (∀ x ∈ F, (I.val x ↔ Red (M.L x l)) ∧ (Red (M.L x l) ∨ M.L x l = 7 - b)) ∧
      ∃ w, Marker I J A b F w ∧ M.L w l = b := by
  exact p.toCentred.sampleOfMiss p.miss F

include q

/-- With the centre sampled at its end, the simultaneous middle
misses both other supports of any second return at this centre. -/
theorem avoid (F : Finset X) :
    ∃ w, Marker I J A b F w ∧ ¬ H.val w ∧ ¬ B.val w := by
  classical
  obtain ⟨E,e⟩ := q.ends.1.pair q.inner
  obtain ⟨G,g⟩ := (forcesNotOfNotFrom (noSelf I)).both
    ((excludeLeaf q.edge q.mid.centre.cover).both
      (excludeLeaf q.mid.right (C := H) (fun z ↦ by have := q.mid.centre.cover z; tauto)))
  have s := I.property.finiteExceptions
  obtain ⟨l,o,t,w,r,wl⟩ := p.sample (F ∪ E ∪ G ∪ s.toFinset)
  obtain ⟨hl,bl⟩ := e l (fun z ↦ o (by simp [z])) (fun y z ↦ t y (by simp [z]))
  obtain ⟨il,u,v⟩ := g l (fun z ↦ o (by simp [z])) (fun y z ↦ (t y (by simp [z])).1)
  have ext : External M I.val l := by
    by_contra n
    exact o (Finset.mem_union_right _ (s.mem_toFinset.mpr n))
  have nr : ¬ Red (M.L w l) := by rw [wl]; have := p.blue; unfold Red; omega
  exact ⟨w,r.restrict (by intro x m; simp [m]),
    fun h ↦ nr (u ext il hl bl w r.centre h),fun h ↦ nr (v ext il bl hl w r.centre h)⟩


include nr
theorem separated : ¬ H.Adj A := by
  intro ha
  have shared := ((q.ends.1.pair p.inner).sample p.left).fromSupport.often
  obtain ⟨F,f⟩ := From.forcesOfOften ha nr shared
  obtain ⟨x,m,h,_⟩ := p.avoid q F
  exact h (f x m.out m.exactOn)

theorem swapLeaf (y : X) : I.val y ∨ H.val y ∨ A.val y := by
  classical
  by_contra! bad
  obtain ⟨F,f⟩ := (forcesNotOfNotFrom (noSelf H)).both
    ((forcesNotOfNotFrom (q.separated q nr)).both (forcesNotOfNotFrom (p.separated q nr)))
  obtain ⟨x,o,t⟩ := q.right (insert y F)
  obtain ⟨hx,bx,ax⟩ := f x (fun w ↦ o (by simp [w])) (fun z w ↦ (t z (by simp [w])).1)
  obtain ⟨e,k⟩ := t y (by simp)
  have yx := k.resolve_left (mt e.mpr bad.2.1)
  obtain ⟨z,l,jz,az⟩ := q.avoid p {x}
  obtain ⟨_,_,_,w,m,_⟩ := p.sample {x,y,z}
  have xz := l.up x (by simp) hx bx
  have zw := m.up z (by simp) jz az
  have wy := m.down y (by simp) bad.1 bad.2.2
  exact tri p.blue yx (step M p.blue xz zw (mt (m.exactOn x (by simp)).mpr ax)) wy


/-- Two returns centred at the same end have nonadjacent leaves. -/
theorem independent : ¬ J.Adj H := by
  classical
  intro jh
  have shared := ((p.ends.1.pair q.ends.1).sample p.left).fromSupport.often
  have hj := From.forcesOfOften jh nr shared
  have jh' := From.forcesOfOften (hj.fromLimit H.property) nr shared.symm
  obtain ⟨u,_,⟨iu,hu⟩,_⟩ := (p.ends.2.sample p.right).fromSupport.meetTest jh' ∅
  obtain ⟨v,_,⟨iv,jv⟩,s⟩ := (q.ends.2.sample q.right).fromSupport.meetTest hj {u}
  have uv := (s u (by simp)).mp hu
  have small := I.property.finiteExceptions
  obtain ⟨x,o,⟨jx,hx,ax⟩,r,_⟩ :=
    (p.ends.1.pair (q.ends.1.pair p.inner)).sample p.left (insert u (insert v small.toFinset))
  have ext : External M I.val x := by
    by_contra bad
    exact o (by simp [bad])
  have xu := reverseRed M ((r u (by simp)).mp iu)
  have xv := reverseRed M ((r v (by simp)).mp iv)
  have ne : M.L x u ≠ M.L x v := fun e ↦ comparable M xu rfl e.symm uv
  obtain ⟨z,iz,xz⟩ := ext _ xu
  obtain ⟨w,iw,xw⟩ := ext _ xv
  have az : A.val z := by
    apply ((p.mid.centre.cover z).resolve_left iz).resolve_left
    intro jz
    exact ne (xz.symm.trans (sameAtBlock jx jz jv (xz.symm ▸ xu) xv))
  have aw : A.val w := by
    apply ((p.swapLeaf q nr w).resolve_left iw).resolve_left
    intro hw
    exact ne ((sameAtBlock hx hu hw xu (xw.symm ▸ xv)).trans xw)
  exact ne (xz.symm.trans ((sameAtBlock ax az aw (xz.symm ▸ xu) (xw.symm ▸ xv)).trans xw))

end LocalCentre

theorem AcrossEnds.reverse (e : AcrossEnds I J b) (k : Blue b) : AcrossEnds J I (7 - b) :=
  ⟨by rw [bd k]; exact e.2,e.1⟩

theorem AcrossEnds.choose (e : AcrossEnds I J b) (nr : ¬ ManyRootExtension M)
    (nm : ¬ EndPattern M) (k : Blue b) (i : I.EndAt (7 - b)) (j : J.EndAt b) :
    ∃ A, LocalCentre I J A b ∨ LocalCentre J I A (7 - b) := by
  obtain ⟨C,d,m⟩ := returnOfTest e.2 k i j
  refine ⟨C,?_⟩
  rcases m.forcedSide e nm with x|y
  · obtain ⟨p,_,_,t⟩ := m.reverse.localCentre nr (e.reverse k) x
    rw [bd k] at p
    exact .inl ⟨p,e,x,t⟩
  obtain ⟨p,_,_,t⟩ := m.localCentre nr e y
  exact .inr ⟨p,e.reverse k,by rw [bd k]; exact y,t⟩

theorem LocalCentre.before (p : LocalCentre I J A b)
    (nr : ¬ ManyRootExtension M) (nm : ¬ EndPattern M) :
    ∃ H B, LocalCentre H I B (7 - b) ∧ Forces M J.val H.val ∧ Forces M H.val J.val := by
  obtain ⟨_,r⟩ := p.ret
  have back : ReflectsAt M I.val (7 - b) :=
    reflectsOfCover nr p.mid.centre.cover J.property A.property p.ends.1 p.inner
  obtain ⟨H,h,i,u⟩ := r.localTriangle p.mid back p.ends.1 p.inner
  have i' : EndFrom M H.val I.val (7 - (7 - b)) := by rwa [bd p.blue]
  have a := i'.opposite (b := 7 - b) (br p.blue) (fun h ↦ nm (.inl h))
  have e := acrossOfHit p.blue (fun h ↦ nm (.inl h)) h (a.sample p.left)
  have shared := ((p.ends.1.pair e.1).sample p.left).fromSupport.often
  have jh := u.fromSupport.forcesOfOften nr shared.symm
  have v := jh.fromLimit J.property
  obtain ⟨B,q⟩ := e.choose nr nm p.blue p.left h
  exact ⟨H,B,q.resolve_left (fun x ↦ p.independent x nr v),jh,v.forcesOfOften nr shared⟩

end RACatalog.S0N2.RA79.PageCover.Vertex
