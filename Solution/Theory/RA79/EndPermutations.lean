/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Dynamics.PeriodicPts.Lemmas

/-! # Two permutations of four or five ends -/

@[expose] public section
namespace RACatalog.S0N2.RA79.PageCover.EndPermutations
open Function

variable {I : Type*} [Fintype I]

/-- On at most five points a permutation with no orbits of length one or two
has a single orbit, since two disjoint orbits would require six points. -/
private theorem single (hi : Fintype.card I ≤ 5) {T : I → I} (ht : Injective T)
    (two : ∀ i, T (T i) ≠ i) (i : I) :
    Bijective (fun k : Fin (Fintype.card I) ↦ T^[k.val] i) := by
  have three (x : I) : 3 ≤ minimalPeriod T x := by
    have pos := minimalPeriod_pos_of_mem_periodicPts (ht.mem_periodicPts x)
    have h := iterate_minimalPeriod (f := T) (x := x)
    by_contra! bad
    rcases (show minimalPeriod T x = 1 ∨ minimalPeriod T x = 2 by omega) with e|e
    · rw [e] at h
      change T x = x at h
      exact two x ((congrArg T h).trans h)
    · rw [e] at h
      exact two x h
  let start (x : I) (k : Fin 3) := T^[k.val] x
  have inj (x : I) : Injective (start x) := fun a b e ↦ Fin.ext
    ((iterate_eq_iterate_iff_of_lt_minimalPeriod
      (a.isLt.trans_le (three x)) (b.isLt.trans_le (three x))).mp e)
  apply (Fintype.bijective_iff_surjective_and_card _).2
  refine ⟨?_, Fintype.card_fin _⟩
  intro j
  have same : periodicOrbit T i = periodicOrbit T j := by
    by_contra diff
    have disj (a b : Fin 3) : start i a ≠ start j b := by
      intro e
      apply diff
      rw [← periodicOrbit_apply_iterate_eq (ht.mem_periodicPts i) a.val,
        ← periodicOrbit_apply_iterate_eq (ht.mem_periodicPts j) b.val]
      exact congrArg (periodicOrbit T) e
    have six := Fintype.card_le_of_injective _ ((inj i).sumElim (inj j) disj)
    rw [Fintype.card_sum, Fintype.card_fin] at six
    omega
  have mem : j ∈ periodicOrbit T i := same.symm ▸ self_mem_periodicOrbit (ht.mem_periodicPts j)
  obtain ⟨n, rfl⟩ := (mem_periodicOrbit_iff (ht.mem_periodicPts i)).mp mem
  have lt := Nat.mod_lt n (minimalPeriod_pos_of_mem_periodicPts (ht.mem_periodicPts i))
  exact ⟨⟨_, lt.trans_le minimalPeriod_le_card⟩, iterate_mod_minimalPeriod_eq⟩

/-- When equal targets force a cross contact, the two permutations are a cycle
and its square, in some order. The equal-target condition alone suffices
without using pair coverage. -/
theorem cycles (lo : 4 ≤ Fintype.card I) (hi : Fintype.card I ≤ 5) (U V : I → I)
    (hu : Injective U) (hv : Injective V) (du : ∀ i, U i ≠ i) (dv : ∀ i, V i ≠ i)
    (sep : ∀ i, U i ≠ V i)
    (_cover : ∀ i j, i ≠ j → U i = j ∨ V i = j ∨ U j = i ∨ V j = i)
    (link : ∀ i j, U i = V j → i ≠ j → V i = j ∨ U j = i) :
    (∃ i, Surjective (fun k : Fin (Fintype.card I) ↦ U^[k.val] i) ∧ ∀ j, V j = U (U j)) ∨
    (∃ i, Surjective (fun k : Fin (Fintype.card I) ↦ V^[k.val] i) ∧ ∀ j, U j = V (V j)) := by
  -- Match the two sources of each target by writing U = V ∘ T.
  choose T eq using fun i ↦ Finite.surjective_of_injective hv (U i)
  have ht : Injective T := fun {i j} h ↦ hu ((eq i).symm.trans ((congrArg V h).trans (eq j)))
  have step (i : I) : V i = T i ∨ U (T i) = i :=
    link i (T i) (eq i).symm (fun e ↦ sep i ((eq i).symm.trans (congrArg V e.symm)))
  have two (i : I) : T (T i) ≠ i := by
    intro h
    have e := (eq (T i)).symm.trans (congrArg V h)
    rcases step i with a|a
    · exact du (T i) (e.trans a)
    · exact dv i (e.symm.trans a)
  -- Agreement of V and T propagates along the orbit. A switch to the
  -- second alternative would close the orbit after three steps.
  by_cases first : ∃ i, V i = T i
  · obtain ⟨i, e⟩ := first
    have all (n : ℕ) : V (T^[n] i) = T (T^[n] i) := by
      induction n with
      | zero => exact e
      | succ n ih =>
        rw [iterate_succ_apply']
        let x := T^[n] i
        apply (step (T x)).resolve_right
        intro bad
        have h : T (T (T x)) = x := hv ((eq (T (T x))).trans (bad.trans ih.symm))
        have ne : (⟨3, lo⟩ : Fin (Fintype.card I)) ≠ ⟨0, by omega⟩ := by simp
        exact ne ((single hi ht two x).1 h)
    have same : V = T := by
      funext j
      obtain ⟨k, rfl⟩ := (single hi ht two i).2 j
      exact all k.val
    right
    refine ⟨i, ?_, fun j ↦ (eq j).symm.trans (congrArg V (congrFun same.symm j))⟩
    rw [same]
    exact (single hi ht two i).2
  · have rev (i : I) : U (T i) = i := (step i).resolve_left (fun e ↦ first ⟨i, e⟩)
    have sq (j : I) : V j = U (U j) := by
      have h : T (U j) = j := hu (rev (U j))
      exact (congrArg V h.symm).trans (eq (U j))
    obtain ⟨i⟩ := Fintype.card_pos_iff.mp (show 0 < Fintype.card I by omega)
    exact .inl ⟨i, (single hi hu (fun j ↦ (sq j) ▸ dv j) i).2, sq⟩

end RACatalog.S0N2.RA79.PageCover.EndPermutations
