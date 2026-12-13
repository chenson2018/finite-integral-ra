/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Solution.Theory.RA79.OrderedSamples

/-! # A shared root for asymmetric iterated red tests -/

@[expose] public section
namespace RACatalog.S0N2.RA79.PageCover.Probe
open Filter Deletion
universe u
variable {X I : Type u} {M : code.Rep X}

theorem variableRoot (nr : ¬ RootInExtension M) (V : Ultrafilter I) (s t : I → X) (z : X)
    (rs : ∀ᶠ i in V, Red (M.L z (s i))) (rt : ∀ᶠ i in V, Red (M.L z (t i)))
    (a : ∀ᶠ i in V, ∀ᶠ j in V, Red (M.L (s i) (t j)))
    (b : ∀ᶠ i in V, ∀ᶠ j in V, ¬ Red (M.L (t i) (s j))) : False := by
  let seen (f : I → X) (x : X) := ∀ᶠ i in V, Red (M.L x (f i))
  have negative {p : I → Prop} (h : ¬ ∀ᶠ i in V, p i) : ∀ᶠ i in V, ¬ p i :=
    Ultrafilter.frequently_iff_eventually.mp (not_eventually.mp h)
  have realize (f : I → X) (Q : X → Prop) (q : ∀ᶠ i in V, Q (f i))
      (moves : ∀ x, ¬ ∀ᶠ i in V, f i = x) : From M (seen f) Q := by
    intro F
    have tests : ∀ᶠ i in V, ∀ x ∈ F, seen f x ↔ Red (M.L x (f i)) := by
      apply (eventually_all_finset F).mpr
      intro x _
      by_cases h : seen f x
      · exact (show ∀ᶠ i in V, Red (M.L x (f i)) from h).mono fun _ r ↦ iff_of_true h r
      exact (negative h).mono fun _ r ↦ iff_of_false h r
    have escapes := (eventually_all_finset F).mpr fun x _ ↦ negative (moves x)
    obtain ⟨i,o,v,w⟩ := (escapes.and (q.and tests)).exists
    exact ⟨f i,fun m ↦ o _ m rfl,v,w⟩
  have left : From M (seen s) (seen t) := by
    apply realize s (seen t) a
    intro x h
    obtain ⟨i,e,r⟩ := (h.and a).exists
    obtain ⟨j,p,n⟩ := (r.and b).exists
    obtain ⟨k,d,m⟩ := (h.and n).exists
    rw [d,← e] at m
    exact m (reverseRed M p)
  have right : From M (seen t) (fun x ↦ ¬ seen s x) := by
    apply realize t
    · exact b.mono fun _ n r ↦ (n.and r).exists.elim fun _ h ↦ h.1 h.2
    intro x h
    obtain ⟨i,e,n⟩ := (h.and b).exists
    obtain ⟨j,m,r⟩ := (n.and a).exists
    obtain ⟨k,d,p⟩ := (h.and r).exists
    rw [d,← e] at p
    exact m (reverseRed M p)
  exact nr (AnchoredHalf.extension (left.sharedRoot right rs rt))

end RACatalog.S0N2.RA79.PageCover.Probe
