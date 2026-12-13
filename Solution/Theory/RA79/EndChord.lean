/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Solution.Theory.RA79.EndPair

/-! # Signs and simultaneous samples along a chord of ends -/

@[expose] public section
namespace RACatalog.S0N2.RA79.PageCover.Vertex
open Deletion
variable {X : Type*} {M : code.Rep X} {A C E : Vertex M} {z : X}

/-- Two tests on the first support and one on the second fix the
orientation whenever the representatives are joined by a red edge. -/
theorem InternalAt.chordTest (h : A.InternalAt 1 z) (cz : C.val z) :
    ∃ F : Finset X, ∀ a c, (∀ x ∈ F, A.val x ↔ Red (M.L x a)) →
      (∀ x ∈ F, C.val x ↔ Red (M.L x c)) → Red (M.L a c) → M.L c a = 1 := by
  classical
  obtain ⟨az,p,ap,zp⟩ := h
  refine ⟨{z,p},fun a c u v ac ↦ ?_⟩
  have za := (u z (by simp)).mp az
  have pa := (u p (by simp)).mp ap
  have zc := (v z (by simp)).mp cz
  have za' := (cyc (.inl rfl : Red 1) zp za pa).1
  exact rev (.inr rfl : Red 2) (cyc (.inr rfl : Red 2) za' zc ac).2

/-- Successive ordinary samples realize both edges, and the contact
or noncontact of the outer pair, over any prescribed finite test. -/
theorem sampleThreeEnds (all : SeparatedEnds M) {b : ℕ} (k : Blue b)
    (s : A.EndAt b) (t : C.EndAt b) (u : E.EndAt b)
    (ac : A.Adj C) (ce : C.Adj E) (F : Finset X) :
    ∃ a ∉ F, ∃ c ∉ F, ∃ e ∉ F,
      (∀ x ∈ F, A.val x ↔ Red (M.L x a)) ∧ (∀ x ∈ F, C.val x ↔ Red (M.L x c)) ∧
      (∀ x ∈ F, E.val x ↔ Red (M.L x e)) ∧ Red (M.L a c) ∧ Red (M.L c e) ∧
      (A.Adj E ↔ Red (M.L a e)) := by
  classical
  obtain ⟨a,ao,⟨ca,ea⟩,p⟩ := ((all.sameTest k s t).both
    (all.sameTest k s u)).fromLimit A.property F
  obtain ⟨c,co,ec,q⟩ := (all.sameTest k t u).fromLimit C.property (insert a F)
  obtain ⟨e,eo,r⟩ := E.property (insert c (insert a F))
  exact ⟨a,ao,c,fun h ↦ co (by simp [h]),e,fun h ↦ eo (by simp [h]),p,
    fun x m ↦ q x (by simp [m]),fun x m ↦ r x (by simp [m]),
    (q a (by simp)).mp (ca.mpr ac),(r c (by simp)).mp (ec.mpr ce),ea.symm.trans (r a (by simp))⟩

/-- Every common point has the same red sign towards all sufficiently
accurate representatives of the second support. -/
theorem InternalAt.chordRight (h : A.InternalAt 1 z) (cz : C.val z)
    (ca : Forces M C.val A.val) {y : X}
    (ay : A.val y) (cy : C.val y) : Forces M C.val (fun c ↦ M.L y c = 1) := by
  classical
  obtain ⟨F,f⟩ := h.chordTest cz
  obtain ⟨G,g⟩ := ca
  refine ⟨insert y (F ∪ G),fun c o q ↦ ?_⟩
  have ac := g c (fun m ↦ o (by simp [m])) (fun x m ↦ q x (by simp [m]))
  obtain ⟨a,_,p⟩ := A.property (insert c (insert y F))
  have r := f a c (fun x m ↦ p x (by simp [m])) (fun x m ↦ q x (by simp [m]))
    (reverseRed M ((p c (by simp)).mp ac))
  exact (cyc (.inl rfl : Red 1) r (reverseRed M ((q y (by simp)).mp cy))
    (reverseRed M ((p y (by simp)).mp ay))).1 |> fun t ↦ rev (.inr rfl : Red 2) t

end RACatalog.S0N2.RA79.PageCover.Vertex
