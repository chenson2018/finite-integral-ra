/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Solution.Theory.RA79.IncomingCapacity

/-!
# Changing one representative while keeping its red support

If a point is in just one unsigned support at an end, either red sign
can be requested there. Changing the sign forces the new representative
out of all blocks shared by the original one and the point. The same
representative escapes all these blocks on any finite test.
-/

@[expose] public section
namespace RACatalog.S0N2.RA79.UnsignedEnd
open Filter Deletion PageCover PageCover.Probe PageCover.Probe.Reciprocal EndColumn

variable {X : Type*} {M : code.Rep X} {b : ℕ} {i h : Index M b}
  {j : Index M (7 - b)} {x : X} {q : Probe M}

structure AlternateRow (i : Index M b) (x : X) (q : Probe M) : Prop where
  far : Far q b
  same : q.support = i.val
  red : Red (col (pick i) x)
  reverse : col q x = 3 - col (pick i) x

theorem alternateOfSingle (k : Blue b) (one : ∀ t : Index M b, t.val x → t = i) :
    ∃ q, AlternateRow i x q := by
  have m : i.val x := one _ (targetMem k (.inl rfl) x) ▸ targetMem k (.inl rfl) x
  have r : Red (col (pick i) x) := redAtIndex m
  obtain ⟨p,f,s,e⟩ := targetRealized (M := M) k (rr r) x
  rw [one _ (targetMem k (rr r) x)] at s
  exact ⟨p,f,s,r,e⟩

namespace AlternateRow

variable (a : AlternateRow i x q)
include a

theorem escape {W : X → Prop} (block : Block M W) (hx : W x)
    (hw : ∀ᶠ n in U X, W ((pick i).val n)) :
    ∀ᶠ n in U X, ¬ W (q.val n) := by
  obtain ⟨d,r,missing⟩ := block x hx
  obtain ⟨n,m,e⟩ := (hw.and (read (pick i) x)).exists
  have ne : col (pick i) x ≠ d := fun bad ↦ missing _ m (e.trans bad)
  have z := a.red
  have l : col q x = d := by rw [a.reverse]; unfold Red at r z; omega
  exact (read q x).mono fun _ u v ↦ missing _ v (u.trans l)

theorem missSelf (k : Blue b) : ∀ᶠ n in U X, ¬ i.val (q.val n) := by
  rw [← a.same]
  apply Ultrafilter.eventually_not.mpr
  intro m
  exact rb (q.tests.hit.mpr m) k (diag k a.far)

/-- At a shared return middle the new row must be on a blue side.
On the lower side it forces all upper points into the switched
support. On the upper side it hits every support containing that side. -/
theorem cut (C : IncidenceCut h j) (hx : C.W x)
    (hw : ∀ᶠ n in U X, C.W ((pick i).val n)) :
    ((∀ᶠ n in U X, j.val (q.val n)) ∧ (∀ y, C.upper y → i.val y)) ∨
    (∀ t : Index M b, (∀ y, C.upper y → t.val y) → ∀ᶠ n in U X, t.val (q.val n)) := by
  have side := (a.escape C.block hx hw).mono fun n outside ↦
    (or_assoc.mpr (C.cover (q.val n))).resolve_right outside
  rcases Ultrafilter.eventually_or.mp side with lo|hi
  · refine .inl ⟨lo.mono fun _ l ↦ C.low _ l,fun y m ↦ ?_⟩
    rw [← a.same]
    exact (lo.and (a.far {y})).mono fun n e ↦
      (e.2 y (Finset.mem_singleton_self _)).resolve_right (C.order _ _ m e.1)
  exact .inr fun _ hit ↦ hi.mono fun _ e ↦ hit _ e

end AlternateRow
end RACatalog.S0N2.RA79.UnsignedEnd
