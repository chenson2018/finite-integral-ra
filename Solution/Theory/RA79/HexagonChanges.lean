/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Solution.Theory.RA79.Hexagon

/-!
# Changing the starting point, traversal and representatives of the cycle
-/

@[expose] public section
namespace RACatalog.S0N2.RA79.PairSamples.Hexagon
open Deletion
variable {X : Type*} {M : code.Rep X} {b d : ℕ} {H L : Fin 3 → Ultrafilter X}

theorem reflect (c : Hexagon M b H L) :
    Hexagon M b (fun i ↦ H (-i)) (fun i ↦ L (-i - 1)) := by
  refine ⟨fun i ↦ c.high _,fun i ↦ c.low _,?_⟩
  intro i j
  rw [c.edges]
  exact (by decide : ∀ i j : Fin 3, (-j - 1 ≠ -i + 1) ↔ j ≠ i + 1) i j

namespace Signs

theorem rotate (s : Signs M H L d) (t : Fin 3) :
    Signs M (fun i ↦ H (t + i)) (fun i ↦ L (t + i)) d := by
  refine ⟨fun i ↦ s.hl _,fun i ↦ s.lh _,fun i ↦ ?_,fun i ↦ ?_⟩
  · rw [← add_assoc]; exact s.forward _
  rw [← add_assoc]; exact s.back _

theorem swap (s : Signs M H L d) : Signs M L (fun i ↦ H (i + 1)) d :=
  ⟨s.forward,s.back,fun i ↦ s.hl (i + 1),fun i ↦ s.lh (i + 1)⟩

theorem reflect (s : Signs M H L d) (r : Red d) :
    Signs M (fun i ↦ H (-i)) (fun i ↦ L (-i - 1)) (3 - d) := by
  refine ⟨fun i ↦ ?_,fun i ↦ ?_,fun i ↦ ?_,fun i ↦ ?_⟩
  · simpa only [sub_add_cancel] using s.back (-i - 1)
  · rw [rd r]
    simpa only [sub_add_cancel] using s.forward (-i - 1)
  · rw [show -(i + 1) = -i - 1 from (by decide : ∀ j : Fin 3, -(j + 1) = -j - 1) i]
    exact s.lh _
  rw [rd r,show -(i + 1) = -i - 1 from (by decide : ∀ j : Fin 3, -(j + 1) = -j - 1) i]
  exact s.hl _

end Signs

private theorem unchanged {H' L' : Fin 3 → Ultrafilter X} (c : Hexagon M b H' L')
    (k : Blue b) (s : Signs M H L d) (i : Fin 3) (h : H' i = H i) (l : L' i = L i) :
    Signs M H' L' d := by
  obtain ⟨a,_,t⟩ := c.signs k
  have eq : a = d := by rw [← t.hl i,h,l,s.hl]
  exact eq ▸ t

/-- Two prescribed contacts suffice to replace the corresponding high
probe. One unchanged diagonal edge determines the orientation. -/
theorem replaceHigh (c : Hexagon M b H L) (k : Blue b) (s : Signs M H L d)
    (i : Fin 3) {P : Ultrafilter X} (p : AtEnd M b P)
    (e : JointRed M P (L i)) (f : JointRed M P (L (i + 2))) :
    Hexagon M b (Function.update H i P) L ∧ Signs M (Function.update H i P) L d := by
  have hit (j : Fin 3) (ne : j ≠ i + 1) : JointRed M P (L j) := by
    rcases (by decide : ∀ i j : Fin 3, j ≠ i + 1 → j = i ∨ j = i + 2) i j ne with rfl|rfl
    · exact e
    exact f
  have g : Hexagon M b (Function.update H i P) L := by
    refine ⟨?_,c.low,?_⟩
    · intro j
      by_cases n : j = i
      · subst j; simpa only [Function.update_self] using p
      rw [Function.update_of_ne n]
      exact c.high j
    intro j t
    by_cases n : j = i
    · subst j
      rw [Function.update_self]
      refine ⟨fun u q ↦ c.noHigh k p ?_,hit t⟩
      intro a
      by_cases eq : a = i + 1
      · rwa [eq,← q]
      exact hit a eq
    rw [Function.update_of_ne n]
    exact c.edges j t
  exact ⟨g,unchanged g k s (i + 1)
    (Function.update_of_ne ((by decide : ∀ i : Fin 3, i + 1 ≠ i) i) _ _) rfl⟩

theorem replaceLow (c : Hexagon M b H L) (k : Blue b) (s : Signs M H L d)
    (i : Fin 3) {Q : Ultrafilter X} (q : AtEnd M (7 - b) Q)
    (e : JointRed M (H i) Q) (f : JointRed M (H (i + 1)) Q) :
    Hexagon M b H (Function.update L i Q) ∧ Signs M H (Function.update L i Q) d := by
  have z : i + 2 + 1 = i := (by decide : ∀ j : Fin 3, j + 2 + 1 = j) i
  have t := (c.swap k).replaceHigh (br k) s.swap i q f.symm (by rw [z]; exact e.symm)
  have g : Hexagon M b H (Function.update L i Q) := by
    refine ⟨c.high,t.1.high,?_⟩
    intro j l
    have a := t.1.edges l (j + 2)
    rw [(by decide : ∀ j : Fin 3, j + 2 + 1 = j) j] at a
    exact (Iff.intro JointRed.symm JointRed.symm).trans
      (a.trans ((by decide : ∀ j l : Fin 3, (j + 2 ≠ l + 1) ↔ l ≠ j + 1) j l))
  exact ⟨g,unchanged g k s (i + 1) rfl
    (Function.update_of_ne ((by decide : ∀ i : Fin 3, i + 1 ≠ i) i) _ _)⟩

end RACatalog.S0N2.RA79.PairSamples.Hexagon
