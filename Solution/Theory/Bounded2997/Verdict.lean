/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Theory.Bounded2997.Cover
public import Solution.Theory.TraceCertificate
import Mathlib.Tactic.IntervalCases

/-!
# The algebra $2997_{3013}$ is not representable, given the checks

When every point of a representation of $2997_{3013}$ is `Hard` (`Bounded2997.Cover`), the
labelling of its pairs by their atoms (`lab`) satisfies the facts `limits` about its intersection
tables (`world`): the positive entries are given by the cycles, the row of the star atom `c` is
bounded by `low` and `high` of `Solution.Theory.Bounded2997.Shells`, and a far point has at least
`farLow f` far star neighbours when the point has `f` far points. The far entries of a point are
the degrees of a hard chart (`farHist`), and the numbers of points at the atoms `a`, `b`, `d`
satisfy a `Budget` (`sample_budget`). A representation has 28, 30, 32 or 34 points, and the trace
certificates of `Solution.Theory.TraceCertificate` exclude labellings with these properties
(`TraceExcluded`, checked by generated modules).

The argument is due to another agent of this project.
-/

@[expose] public section

namespace Cslib.RelationAlgebra

namespace Bounded2997

open Bounded StarFlow Trace Finset

variable {X : Type} [Fintype X]

/-- The labelling of the pairs of a representation by their atoms. -/
abbrev lab (R : C.Rep X) : X → X → Fin 5 := color R rfl

/-- The facts about the intersection tables of the representations of $2997_{3013}$. -/
def limits : Limits where
  enabled k i j := C.cyc j i k
  low := low
  high := high
  farLow f := [0, 0, 0, 0, 0, 0, 0, 1, 2, 2, 3].getD f 0

theorem farLow_le (f : ℕ) : limits.farLow f ≤ minDeg f := by
  by_cases h : f < 11
  · interval_cases f <;> decide
  · obtain ⟨k, rfl⟩ : ∃ k, f = k + 11 := ⟨f - 11, by omega⟩
    exact Nat.zero_le _

theorem degree_lab (R : C.Rep X) (x : X) (k : Fin 5) : degree (lab R) x k = (ball R x k).card := by
  unfold degree ball
  congr 1

theorem card_of_chart (R : C.Rep X) (x : X) {f g : ℕ} (ch : Chart R x f g) :
    (shell R x 4).card = f := by
  have size := Fintype.card_congr (chartEquiv ch)
  rw [Fintype.card_fin, Fintype.card_coe] at size
  exact size.symm

/-- The labelling of a representation in which every point is hard satisfies the facts
`limits`. -/
theorem world (R : C.Rep X) (hard : ∀ x, Hard R x) : World limits (lab R) := by
  classical
  let G := graph R laws
  have five (y : X) : (ball R y 3).card = 5 := degree_five R y
  refine ⟨⟨fun u v => Fin.ext (G.sym u v), ?_⟩, ?_, ?_, ?_⟩
  · intro y i
    fin_cases i
    · rw [degree_lab]
      exact shell_zero R y
    · rfl
    · rfl
    · rw [degree_lab]
      exact five y
    · rfl
  · intro u v
    simpa [lab, color, Fin.ext_iff] using R.eq_zero_iff u v
  · intro u v i j
    exact entry_pos R G.sym rfl u v i j
  · intro u v j
    have t := StarFlow.total R rfl 3 u v
    rw [sum_five] at t
    change _ = (ball R v 3).card at t
    rw [five] at t
    have r := range (lab R u v) j (cnt R 3 u v) (signature G rfl 3 1 2 rfl rfl rfl u v) t
      (zero_cap R 3 u v)
    rw [sparse_entry]
    refine ⟨?_, r.2⟩
    unfold Limits.sLo
    split
    · rename_i h
      obtain ⟨far, rfl⟩ := h
      obtain ⟨f, g, mem, ⟨ch⟩⟩ := hard u
      have fv : v ∈ shell R u 4 := (mem_shell _ _ _ _).2 (congrArg Fin.val far)
      obtain ⟨i, eq⟩ := (chartEquiv ch).surjective ⟨v, fv⟩
      have val : (ch.point i).val = v := congrArg Subtype.val eq
      have deg4 : (sample (lab R) u).2.2 = f := by
        change degree (lab R) u 4 = f
        rw [degree_lab]
        exact card_of_chart R u ch
      rw [deg4, ← val]
      exact (farLow_le f).trans (((chartGood mem).2 i).trans_eq (count R u ch i).symm)
    · exact r.1

/-- The degree sequences of the hard charts. -/
def hists : List (List ℕ) := charts.map fun fg => (List.finRange fg.1).map (rowSize fg.2)

/-- The far entries of a hard point are the degrees of its chart. -/
theorem farHist (R : C.Rep X) (x : X) (hard : Hard R x) : ∃ h ∈ hists, FarHist (lab R) x h := by
  classical
  obtain ⟨f, g, mem, ⟨ch⟩⟩ := hard
  refine ⟨_, List.mem_map.mpr ⟨_, mem, rfl⟩, fun cost => ?_⟩
  rw [List.map_map, ← Fin.sum_univ_def]
  have filt : univ.filter (fun y => lab R x y = 4) = shell R x 4 := by
    ext z
    simp [color, Fin.ext_iff]
  simp only [mark, ite_mul, one_mul, zero_mul]
  rw [← sum_filter, filt, ← sum_attach (shell R x 4)]
  change (∑ y : ↥(shell R x 4), cost (entry (lab R) x y.val 3 4)) = _
  rw [← (chartEquiv ch).sum_comp (fun y : ↥(shell R x 4) => cost (entry (lab R) x y.val 3 4))]
  apply sum_congr rfl
  intro i _
  change cost (entry (color R rfl) x (ch.point i).val 3 4) = _
  rw [sparse_entry]
  exact congrArg cost (count R x ch i)

/-- The numbers of points at the atoms `a`, `b` and `d` from a hard point satisfy a `Budget`. -/
theorem sample_budget (R : C.Rep X) (x : X) (hard : Hard R x) :
    Budget (Fintype.card X) (sample (lab R) x).1 (sample (lab R) x).2.1 (sample (lab R) x).2.2 := by
  classical
  have b := budget (book R x) (costly R x hard)
  simpa only [sample, degree_lab] using b

/-- No labelling of a set of `n` points with the facts `limits`, profiles in `P` and the degree
sequences of hard charts as far entries exists. -/
def TraceExcluded (n : ℕ) (P : List Profile) : Prop :=
  ∀ {X : Type} [Fintype X] {L : X → X → Fin 5}, World limits L → Fintype.card X = n →
    (∀ x, sample L x ∈ P) → (∀ x, ∃ h ∈ hists, FarHist L x h) → X → False

/-- A representation of the code of $2997_{3013}$ is impossible, given the checks. -/
theorem false_of_excluded (cover : ∀ f, 4 ≤ f → f ≤ 10 → Covered f)
    (t28 : TraceExcluded 28 Profiles28) (t30 : TraceExcluded 30 Profiles30)
    (t32 : TraceExcluded 32 Profiles32) (t34 : TraceExcluded 34 Profiles34)
    {X : Type} [Nonempty X] (R : C.Rep X) : False := by
  classical
  have := finite_base (graph R laws)
  let _ := Fintype.ofFinite X
  have hard := all_hard cover R
  obtain ⟨x⟩ := ‹Nonempty X›
  have lo := lower R x (hard x)
  have hi := bound34 R x
  obtain ⟨t, ht⟩ := (degree_parity R).1
  have w := world R hard
  have far := fun y => farHist R y (hard y)
  have sb := fun y => sample_budget R y (hard y)
  have orders : Fintype.card X = 28 ∨ Fintype.card X = 30 ∨ Fintype.card X = 32 ∨
      Fintype.card X = 34 := by omega
  rcases orders with h | h | h | h
  · exact t28 w h (fun y => allowed28 (h ▸ sb y)) far x
  · exact t30 w h (fun y => allowed30 (h ▸ sb y)) far x
  · exact t32 w h (fun y => allowed32 (h ▸ sb y)) far x
  · exact t34 w h (fun y => allowed34 (h ▸ sb y)) far x

end Bounded2997

namespace IntegralAtom

variable {s n : ℕ}

/-- The complex algebra of `ofCycles g` is not representable when its code is that of
$2997_{3013}$ and the finite checks of `Bounded2997.false_of_excluded` pass. -/
theorem not_representable_of_bounded2997 {g : Finset (Cycle (Fin s) (Fin n))}
    [LawfulAtomStructure (ofCycles (g : Set (Cycle (Fin s) (Fin n))))]
    (hk : (cycleCode g).k = 5) (hm : (cycleCode g).mask = Bounded2997.C.mask)
    (cover : ∀ f, 4 ≤ f → f ≤ 10 → Bounded2997.Covered f)
    (t28 : Bounded2997.TraceExcluded 28 Bounded2997.Profiles28)
    (t30 : Bounded2997.TraceExcluded 30 Bounded2997.Profiles30)
    (t32 : Bounded2997.TraceExcluded 32 Bounded2997.Profiles32)
    (t34 : Bounded2997.TraceExcluded 34 Bounded2997.Profiles34) :
    ¬Representable (ComplexAlgebra (ofCycles (g : Set (Cycle (Fin s) (Fin n))))) := by
  intro hr
  obtain ⟨X, _, ⟨R⟩⟩ := (cycleCodeSound g).representable_iff.mp hr
  exact Bounded2997.false_of_excluded cover t28 t30 t32 t34 (R.recode hk hm)

end IntegralAtom

end Cslib.RelationAlgebra
