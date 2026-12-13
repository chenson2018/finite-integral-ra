/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Solution.Theory.RA79.CentredSamples
public import Solution.Theory.RA79.EndOpen
public import Solution.Theory.RA79.EndDirections

/-! # Interchanging leaves at a common centre -/

@[expose] public section
namespace RACatalog.S0N2.RA79.PageCover.Vertex.Centred
open Deletion
variable {X : Type*} {M : code.Rep X} {I J A H B : Vertex M} {b : ℕ}
  (p : Centred I J A b) (q : Centred I H B b) (all : EndReflection M)

include p q all

/-- With the centre sampled at its end, the simultaneous middle
misses both other supports of any second return at this centre. -/
theorem avoid (F : Finset X) :
    ∃ w, Marker I J A b F w ∧ ¬ H.val w ∧ ¬ B.val w := by
  classical
  obtain ⟨E,e⟩ := (From.forceEnd (q.edge.endSymm all q.i q.j) all (br p.blue)).pair
    (From.forceEnd q.contact all (br p.blue))
  obtain ⟨G,g⟩ := (forcesNotOfNotFrom (noSelf I)).both
    ((excludeLeaf q.edge q.mid.centre.cover).both
      (excludeLeaf q.mid.right (C := H) (fun z ↦ by have := q.mid.centre.cover z; tauto)))
  have s := I.property.finiteExceptions
  obtain ⟨l,o,t,w,r,wl⟩ := p.sample all (F ∪ E ∪ G ∪ s.toFinset)
  obtain ⟨hl,bl⟩ := e l (fun z ↦ o (by simp [z])) (fun y z ↦ t y (by simp [z]))
  obtain ⟨il,u,v⟩ := g l (fun z ↦ o (by simp [z])) (fun y z ↦ (t y (by simp [z])).1)
  have ext : External M I.val l := by
    by_contra n
    exact o (Finset.mem_union_right _ (s.mem_toFinset.mpr n))
  have nr : ¬ Red (M.L w l) := by rw [wl]; have := p.blue; unfold Red; omega
  exact ⟨w,r.restrict (by intro x m; simp [m]),
    fun h ↦ nr (u ext il hl bl w r.centre h),fun h ↦ nr (v ext il bl hl w r.centre h)⟩

theorem separated : ¬ A.Adj H := by
  intro ah
  have v := (From.forceEnd ah all q.blue).sample q.right
  obtain ⟨F,f⟩ := all.shared v (p.shared all q.j q.edge)
  obtain ⟨x,m,h,_⟩ := p.avoid q all F
  exact h (f x m.out m.exactOn)

theorem swapLeaf (y : X) : I.val y ∨ H.val y ∨ A.val y := by
  classical
  by_contra! bad
  obtain ⟨F,f⟩ := (all.testEnds q.blue H.val q.blue q.right).pair
    ((all.test q.blue (Q := B.val) (fun v ↦
      (all.shared v (q.shared all q.j q.edge)).fromLimit B.property)).pair (all.test q.blue
      (Q := A.val) (fun v ↦ (all.shared v (p.shared all q.j q.edge)).fromLimit A.property)))
  obtain ⟨x,o,t⟩ := q.right (insert y F)
  obtain ⟨h,u,v⟩ := f x (fun w ↦ o (by simp [w])) (fun z w ↦ t z (by simp [w]))
  have hx := mt h.mp (noSelf H)
  have bx := mt u.mp (q.miss all)
  have ax := mt v.mp (p.separated q all)
  obtain ⟨e,k⟩ := t y (by simp)
  have yx := k.resolve_left (mt e.mpr bad.2.1)
  obtain ⟨z,l,jz,az⟩ := q.avoid p all {x}
  obtain ⟨w,m⟩ := p.marker all {x,y,z}
  have xz := l.up x (by simp) hx bx
  have zw := m.up z (by simp) jz az
  have wy := m.down y (by simp) bad.1 bad.2.2
  exact tri p.blue yx (step M p.blue xz zw (mt (m.exactOn x (by simp)).mpr ax)) wy

theorem independent (G : EndDiagram M) : ¬ J.Adj H :=
  G.independentLeaves all (br p.blue) p.left p.j q.j p.mid.centre.cover
    (p.swapLeaf q all) p.edge p.contact q.edge

end RACatalog.S0N2.RA79.PageCover.Vertex.Centred
