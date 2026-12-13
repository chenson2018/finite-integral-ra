/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Solution.Theory.RA79.DirectedTenRules
public import Solution.Theory.RA79.Arrows
import Mathlib.Data.Fintype.Pigeonhole

/-!
# Closing the directed ten-cycle argument

The witness test only needs one orientation. If its orientation implication
fails, reverse both the cyclic indexing and the red labels. The six entries
of each resulting ordinary row forbid the two blue gaps and one red gap
of `noPentagon` for either choice of blue direction.
-/

@[expose] public section
namespace RACatalog.S0N2.RA79.PairSamples
open Filter Deletion
variable {X : Type*} {M : code.Rep X} {b d : ℕ} {p : Fin 10 → Ultrafilter X}

private theorem reversedLabel (k : Blue b) (r : Red d) :
    ∀ i j : Fin 10, directedLabel b d 10 true (-i).val (-j).val =
      directedLabel b (3 - d) 10 true i.val j.val := by
  rcases k with rfl|rfl <;> rcases r with rfl|rfl <;> decide

theorem DirectedPattern.reverseTen (a : DirectedPattern M b d 10 true p)
    (k : Blue b) (r : Red d) :
    DirectedPattern M b (3 - d) 10 true (fun i ↦ p (-i)) := by
  have parity : ∀ i : Fin 10, (-i).val % 2 = i.val % 2 := by decide
  constructor
  · intro i
    have t := a.ends (-i)
    unfold directedEnd at t
    rw [parity] at t
    exact t
  intro i j u
  exact (a.labels (-i) (-j) (by rwa [parity,parity])).trans (reversedLabel k r i j)

theorem PentagonLabels.impossible [Nonempty X] (a : PentagonLabels M b d)
    (k : Blue b) (r : Red d) : False := by
  obtain ⟨H,S,T,h⟩ := a
  choose f next second lowS lowT upS upT using h
  have tri {x y : X} (P : Ultrafilter X) :
      code.cyc (M.L x y) (first M (pure y) P) (first M (pure x) P) = true := by
    have u : first M (pure x) (pure y) = M.L x y :=
      firstPureOfEventually (show ∀ᶠ z in (pure y : Ultrafilter X), M.L x z = M.L x y from rfl)
    rw [← u]
    exact triangle M (pure x) (pure y) P
  have proper {x y} (s : Red (M.L x y)) (eq : f x = f y) : False := by
    have t := tri (x := x) (y := y) (H (f x + 2))
    rw [second,eq,second] at t
    rcases s with s|s <;> rw [s] at t <;> rcases r with rfl|rfl <;> contradiction
  have redGap {x y} (gap : f y - f x = 4) (e : M.L x y = 3 - d) : False := by
    have t := tri (x := x) (y := y) (H (f y + 2))
    rw [e,second,show f y + 2 = f x + 1 by omega,next] at t
    rcases r with rfl|rfl <;> contradiction
  have blueGap {x y} {P : Ultrafilter X} (u : first M (pure x) P = 7 - b)
      (v : first M (pure y) P = b) (e : M.L x y = b) : False := by
    have t := tri (x := x) (y := y) P
    rw [e,v,u] at t
    rcases k with rfl|rfl <;> contradiction
  obtain ⟨root⟩ := ‹Nonempty X›
  have : Infinite X := catalogInfinite (sound.saturated_networkOfRep M) root
  obtain ⟨x,y,ne,eq⟩ := Finite.exists_ne_map_eq_of_infinite f
  refine noPentagon M f (a := 4) (c := 3) (by decide) (by decide)
    (fun {_ _} e ↦ proper e) (rr r) k redGap ?_ ?_ ne eq
  · intro u v h
    rw [show -(4 : Fin 5) = 1 by decide] at h
    exact blueGap (upS u) (by rw [show f u + 1 = f v by omega]; exact lowS v)
  intro u v h
  rw [show -(3 : Fin 5) = 2 by decide] at h
  exact blueGap (upT u) (by rw [show f u + 2 = f v by omega]; exact lowT v)

end RACatalog.S0N2.RA79.PairSamples
