/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Solution.Theory.RA79.HexagonPoint0
public import Solution.Theory.RA79.HexagonPoint1
public import Solution.Theory.RA79.Hexagon
public import Solution.Theory.RA79.HexagonChanges
import Mathlib.Tactic.FinCases

/-!
# The three classes of signed hits

Every row has a red comparison to at least one cycle probe. If it has
hits at both ends, each of these hits determines the same class.
-/

@[expose] public section
namespace RACatalog.S0N2.RA79.PairSamples.Hexagon
open Filter Deletion
variable {X : Type*} {M : code.Rep X} {b d : ℕ} {H L : Fin 3 → Ultrafilter X}
  {P : Ultrafilter X} {i j : Fin 3}

def HighColour (M : code.Rep X) (H : Fin 3 → Ultrafilter X) (d : ℕ)
    (P : Ultrafilter X) (i : Fin 3) :=
  first M P (H i) = d ∨ first M P (H (i + 2)) = 3 - d

def LowColour (M : code.Rep X) (L : Fin 3 → Ultrafilter X) (d : ℕ)
    (P : Ultrafilter X) (i : Fin 3) :=
  first M P (L i) = 3 - d ∨ first M P (L (i + 1)) = d

theorem hit (c : Hexagon M b H L) (k : Blue b) (P : Ultrafilter X) :
    ∃ i, Red (first M P (H i)) ∨ Red (first M P (L i)) := by
  obtain ⟨d,r,s⟩ := c.signs k
  by_contra no
  have h (i) := ((c.high i).colour P).resolve_left fun t ↦ no ⟨i,Or.inl t⟩
  have l (i) := ((c.low i).colour P).resolve_left fun t ↦ no ⟨i,Or.inr t⟩
  obtain ⟨x,a,z⟩ := ((eventually_all.mpr fun i ↦ read M P (H i)).and
    (eventually_all.mpr fun i ↦ read M P (L i))).exists
  exact c.point0 k r s x (fun i ↦ (firstPureOfEventually (a i)).trans (h i))
    (fun i ↦ (firstPureOfEventually (z i)).trans (l i))

theorem incompatible (c : Hexagon M b H L) (k : Blue b) (r : Red d) (s : Signs M H L d)
    (u : first M P (H 0) = d) (v : first M P (L 1) = 3 - d) : False := by
  obtain ⟨x,h,l⟩ := ((read M P (H 0)).and (read M P (L 1))).exists
  exact c.point1 k r s (x := x) ((firstPureOfEventually h).trans u)
    ((firstPureOfEventually l).trans v)

theorem highColourOfHit (r : Red d) (h : Red (first M P (H i))) :
    ∃ j, HighColour M H d P j := by
  by_cases t : first M P (H i) = d
  · exact ⟨i,Or.inl t⟩
  refine ⟨i + 1,Or.inr ?_⟩
  rw [(by decide : ∀ i : Fin 3, i + 1 + 2 = i) i]
  unfold Red at r h
  omega

theorem lowColourOfHit (r : Red d) (h : Red (first M P (L i))) :
    ∃ j, LowColour M L d P j := by
  by_cases t : first M P (L i) = d
  · refine ⟨i + 2,Or.inr ?_⟩
    rwa [(by decide : ∀ i : Fin 3, i + 2 + 1 = i) i]
  refine ⟨i,Or.inl ?_⟩
  unfold Red at r h
  omega

theorem colour (c : Hexagon M b H L) (k : Blue b) (r : Red d) (P : Ultrafilter X) :
    ∃ i, HighColour M H d P i ∨ LowColour M L d P i := by
  obtain ⟨_,h|l⟩ := c.hit k P
  · obtain ⟨i,t⟩ := highColourOfHit r h
    exact ⟨i,Or.inl t⟩
  obtain ⟨i,t⟩ := lowColourOfHit r l
  exact ⟨i,Or.inr t⟩

private theorem matchZero (c : Hexagon M b H L) (k : Blue b) (r : Red d)
    (s : Signs M H L d) (u : first M P (H 0) = d) (v : LowColour M L d P j) : j = 0 := by
  have miss (a : Red (first M P (L 2))) : False := by
    have z : first M (H 0) (L 2) = 3 - d := s.back 2
    have t := triangle M P (H 0) (L 2)
    rw [u,z] at t
    exact Rules.neqR r (red_cycle r (rr r) a t).1
  have other (a : first M P (L 0) = d) : False := by
    have t := triangle M P (H 0) (L 0)
    rw [u,s.hl,a] at t
    exact Rules.neqR r (red_cycle r r r t).2
  fin_cases j
  · rfl
  · rcases v with m|m
    · exact (c.incompatible k r s u m).elim
    exact (miss (m.symm ▸ r)).elim
  rcases v with m|m
  · exact (miss (m.symm ▸ rr r)).elim
  exact (other m).elim

private theorem matchPositive (c : Hexagon M b H L) (k : Blue b) (r : Red d)
    (s : Signs M H L d) (u : first M P (H i) = d) (v : LowColour M L d P j) : i = j := by
  have g : LowColour M (fun t ↦ L (i + t)) d P (j - i) := by
    simp only [LowColour]
    simpa only [LowColour,← add_assoc,add_sub_cancel] using v
  have m := (c.rotate i).matchZero k r (s.rotate i) (P := P) (by simpa using u) g
  exact (sub_eq_zero.mp m).symm

theorem matchColour (c : Hexagon M b H L) (k : Blue b) (r : Red d)
    (s : Signs M H L d) (h : HighColour M H d P i) (l : LowColour M L d P j) : i = j := by
  rcases h with u|u
  · exact c.matchPositive k r s u l
  have a : first M P ((fun t ↦ H (-t)) (-(i + 2))) = 3 - d := by simpa using u
  have z : LowColour M (fun t ↦ L (-t - 1)) (3 - d) P (-(j + 2)) := by
    simp only [LowColour]
    rw [rd r, (by decide : ∀ j : Fin 3, -(-(j + 2)) - 1 = j + 1) j,
      (by decide : ∀ j : Fin 3, -(-(j + 2) + 1) - 1 = j) j]
    exact Or.symm l
  have eq := c.reflect.matchPositive k (rr r) (s.reflect r) a z
  exact add_right_cancel (neg_injective eq)

end RACatalog.S0N2.RA79.PairSamples.Hexagon
