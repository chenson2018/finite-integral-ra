/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Solution.Theory.RA79.PentagonApply

/-!
# Ordered comparisons with the opposite end

If two probes at one end have no outgoing ordered red comparison
to the other end, a joint red contact forces hits in both orders.
-/

@[expose] public section
namespace RACatalog.S0N2.RA79.PairSamples
open Filter Deletion
variable {X : Type*} {M : code.Rep X} {b a : ℕ} {H L W K : Ultrafilter X}

def Silent (M : code.Rep X) (b : ℕ) (H : Ultrafilter X) : Prop :=
  ∀ L, AtEnd M (7 - b) L → ¬ Red (first M H L)

theorem noSelf (M : code.Rep X) (H : Ultrafilter X) : ¬ Red (first M H H) := by
  have t := triangle M H H H
  rintro (e|e) <;> rw [e] at t <;> contradiction

theorem Mixed.aboveHits (m : Mixed M H L W b a) (k : Blue b)
    (hi : AtEnd M b H) (u : first M K W = 7 - b) : Red (first M K H) := by
  apply (hi.colour K).resolve_right
  intro e
  have t := m.hw.before K
  rw [u,e] at t
  rcases k with rfl|rfl <;> contradiction

theorem Mixed.belowHits (m : Mixed M H L W b a) (k : Blue b)
    (u : first M K W = b) : Red (first M K L) := by
  apply (m.lo.colour K).resolve_right
  intro e
  have t := m.wl.before K
  rw [u,e] at t
  rcases k with rfl|rfl <;> contradiction

theorem Mixed.sourceMark (m : Mixed M H L W b a) (k : Blue b) (r : Red a)
    (hi : AtEnd M b H) (s : Silent M b H) : first M H W = 3 - a := by
  have up : first M H W ≠ 7 - b := fun t ↦ noSelf M H (m.aboveHits k hi t)
  have down : first M H W ≠ b := fun t ↦ s L m.lo (m.belowHits k t)
  have ne : first M H W ≠ a := fun t ↦
    noSelf M L (m.belowHits k (m.below W (m.bounds k hi).2 t))
  have range := rangeFirst (m.escapes k hi) M H
  unfold Blue Red at *
  omega

theorem Silent.incoming (s : Silent M b H) (t : Silent M b K)
    (k : Blue b) (hi : AtEnd M b H) (r : Red a) (e : Joint M H K a) :
    Red (first M K H) := by
  obtain ⟨L,W,m⟩ := mixed (M := M) H k (rr r)
  have c := m.sourceMark k (rr r) hi s
  rw [show 3 - (3 - a) = a by unfold Red at r; omega] at c
  have bad : ¬ Red (first M K W) := by
    have p := e.after W
    rw [c] at p
    rintro (f|f) <;> rw [f] at p <;> rcases r with rfl|rfl <;> contradiction
  have down : first M K W ≠ b := fun u ↦ t L m.lo (m.belowHits k u)
  have range := rangeFirst (m.escapes k hi) M K
  apply m.aboveHits k hi
  unfold Red at bad
  unfold Blue at k
  omega

end RACatalog.S0N2.RA79.PairSamples

namespace RACatalog.S0N2.RA79.EndColumn.HighGraph
open Filter Deletion PairSamples
variable {X : Type*} {M : code.Rep X} {b : ℕ} {P Q : Node M b}

theorem Touch.contact (h : Touch P Q) : ∃ a, Red a ∧ Joint M (law P) (law Q) a := by
  rcases h with e|e|e
  · exact ⟨_,by rw [lawLabel]; exact e,separate M (law P) (law Q)⟩
  · have t := separate M (law Q) (law P)
    rw [lawLabel] at t
    exact ⟨_,by rcases e with f|f <;> rw [f] <;> unfold Red <;> decide,t.reverse⟩
  have split : ∀ᶠ i in PageCover.Probe.U X,
      ∃ a : Fin 5, Red a.val ∧ M.L (P.val.val i) (Q.val.val i) = a.val :=
    e.mono fun i r ↦ ⟨⟨_,M.lt _ _⟩,r,rfl⟩
  obtain ⟨a,g⟩ := Ultrafilter.eventually_exists_iff.mp split
  obtain ⟨_,r,_⟩ := g.exists
  exact ⟨_,r,ofMaps _ _ _ (g.mono fun _ u ↦ u.2)⟩

theorem Touch.both (e : Touch P Q) (k : Blue b)
    (s : Silent M b (law P)) (t : Silent M b (law Q)) : Both P Q := by
  obtain ⟨_,a,g⟩ := e.contact
  obtain ⟨_,d,f⟩ := e.symm.contact
  exact ⟨by rw [Hit,← lawLabel]; exact t.incoming s k (lawAtEnd Q) d f,
    by rw [Hit,← lawLabel]; exact s.incoming t k (lawAtEnd P) a g⟩

end RACatalog.S0N2.RA79.EndColumn.HighGraph
