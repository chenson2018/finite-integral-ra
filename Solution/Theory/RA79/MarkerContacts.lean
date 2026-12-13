/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Solution.Theory.RA79.CentredSamples

/-! # A blue path through an extreme point forces contact of middle samples -/

@[expose] public section
namespace RACatalog.S0N2.RA79.PageCover.Vertex.Centred
open Deletion
variable {X : Type*} {M : code.Rep X} {I J K A B : Vertex M} {b : ℕ}
  {p : Centred I J A b}

theorem Test.mono {P Q : X → Prop} (t : p.Test P) (f : ∀ x, P x → Q x) : p.Test Q := by
  obtain ⟨F,u⟩ := t
  exact ⟨F,fun x h ↦ f x (u x h)⟩

/-- An extreme K representative and a second middle marker would
give a three-step blue path against the first marker chain. -/
theorem nextMarker (p : Centred I J A b) (q : Centred J K B (7 - b))
    (all : EndReflection M) (ak : ¬ A.Adj K) (bi : ¬ B.Adj I)
    (ik : I.Adj K) : q.Test A.val := by
  classical
  obtain ⟨F,f⟩ := p.avoids ak
  obtain ⟨w,m⟩ := p.marker all F
  have kw := f w m
  obtain ⟨L,l⟩ := (all.testEnds q.blue K.val q.blue q.right).pair
    ((all.test q.blue (Q := A.val) (fun v ↦
      (all.shared v (p.shared all q.j ik)).fromLimit A.property)).pair (all.test q.blue
      (Q := B.val) (fun v ↦ (all.shared v (q.shared all q.j q.edge)).fromLimit B.property)))
  obtain ⟨z,o,t⟩ := q.right (insert w L)
  obtain ⟨a,c,e⟩ := l z (fun u ↦ o (by simp [u])) (fun x u ↦ t x (by simp [u]))
  obtain ⟨h,g⟩ := t w (by simp)
  have wz := g.resolve_left (mt h.mpr kw)
  obtain ⟨H,v⟩ := q.avoids bi
  refine ⟨insert z H,fun y n ↦ ?_⟩
  have zy := n.up z (by simp) (mt a.mp (noSelf K)) (mt e.mp (q.miss all))
  have iy := v y (n.restrict (Finset.subset_insert _ _))
  by_contra ay
  obtain ⟨x,r⟩ := p.marker all {w,z,y}
  have yx := flip M p.blue (r.down y (by simp) iy ay)
  have zx := step M q.blue zy yx (mt (r.exactOn z (by simp)).mpr (mt c.mp ak))
  exact tri q.blue wz zx (flip M p.blue (r.up w (by simp) m.leaf m.self))

end RACatalog.S0N2.RA79.PageCover.Vertex.Centred
