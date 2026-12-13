/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Solution.Theory.RA79.CrossRows
public import Solution.Theory.RA79.EndPentagon
import Mathlib.Data.Fintype.Pigeonhole

/-!
# The five ordinary types forced by a directed ten-cycle are impossible

Each point of type i sends a fixed red sign to H(i+2) and its
opposite to H(i+1). Two separators per type forbid blue steps
forward by one or two types. The extraction of these labels is
the external check in high_triangles/parallel/cycles.
-/

@[expose] public section
namespace RACatalog.S0N2.RA79.PairSamples
open Filter Deletion
variable {X : Type*} {M : code.Rep X} {d : ℕ}

theorem cyclePentagon [Nonempty X] (r : Red d) (k : X → Fin 5)
    (H S T : Fin 5 → Ultrafilter X)
    (next : ∀ x, ∀ᶠ z in H (k x + 1), M.L x z = 3 - d)
    (second : ∀ x, ∀ᶠ z in H (k x + 2), M.L x z = d)
    (below : ∀ x, (∀ᶠ z in S (k x), M.L x z = 3) ∧
      (∀ᶠ z in T (k x), M.L x z = 3))
    (above : ∀ x, (∀ᶠ z in S (k x + 1), M.L x z = 4) ∧
      (∀ᶠ z in T (k x + 2), M.L x z = 4)) : False := by
  have proper {x y} (red : Red (M.L x y)) (eq : k x = k y) : False := by
    have u := second x
    rw [eq] at u
    obtain ⟨z,a,c⟩ := (u.and (second y)).exists
    exact sameRed M (a.symm ▸ r) (a.trans c.symm) red
  have redGap {x y} (h : k y - k x = 4) (e : M.L x y = 3 - d) : False := by
    have eq : k y + 2 = k x + 1 := by omega
    have u := second y
    rw [eq] at u
    obtain ⟨z,a,c⟩ := ((next x).and u).exists
    exact comparable M (rr r) e a (c.symm ▸ r)
  have gap {x y} {P : Ultrafilter X}
      (a : ∀ᶠ z in P, M.L x z = 4) (c : ∀ᶠ z in P, M.L y z = 3)
      (e : M.L x y = 3) : False := by
    obtain ⟨z,u,v⟩ := (a.and c).exists
    have t := M.cyc x z y
    rw [e,v,u] at t
    contradiction
  obtain ⟨root⟩ := ‹Nonempty X›
  have : Infinite X := catalogInfinite (sound.saturated_networkOfRep M) root
  obtain ⟨x,y,ne,eq⟩ := Finite.exists_ne_map_eq_of_infinite k
  refine noPentagon M k (a := 4) (c := 3) (b := 3) (by decide) (by decide)
    (fun {_ _} e ↦ proper e) (rr r) (.inl rfl) redGap ?_ ?_ ne eq
  · intro u v h
    rw [show -(4 : Fin 5) = 1 by decide] at h
    have a := (above u).1
    rw [show k u + 1 = k v by omega] at a
    exact gap a (below v).1
  intro u v h
  rw [show -(3 : Fin 5) = 2 by decide] at h
  have a := (above u).2
  rw [show k u + 2 = k v by omega] at a
  exact gap a (below v).2

end RACatalog.S0N2.RA79.PairSamples
