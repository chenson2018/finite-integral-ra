/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Solution.Theory.RA79.EndSetup
public import Solution.Theory.RA79.LimitIsolation
import Mathlib.Data.Finset.Order

/-! # Stabilization of nested neighbourhoods of limits -/

@[expose] public section
namespace RACatalog.S0N2.RA79.PageCover.Vertex
open Filter
variable {X : Type*} {M : code.Rep X}
  (free : ∀ x y c e, ¬ HalfGraph M x y c e)

include free in
/-- Every column of the limiting row agrees somewhere with a single
finite selection of rows. Both contacts and missing contacts count. -/
theorem finiteRowTest {ι : Type*} (P : ι → Vertex M) (A : Vertex M)
    (h : Approximates (fun i ↦ (P i).val) A.val) :
    ∃ S : Finset ι, ∀ B : Vertex M, ∃ i ∈ S, A.Adj B ↔ (P i).Adj B := by
  classical
  obtain ⟨S,t⟩ := h.positiveTest free (fun i ↦ (P i).property)
  refine ⟨S,fun B ↦ ?_⟩
  obtain ⟨x,_,o,_⟩ :=
    (observe free ((S.finite_toSet.image P).insert A) B).fromLimit B.property ∅
  let : Nonempty X := ⟨x⟩
  obtain ⟨⟨y,ay⟩,z,az⟩ := A.property.both
  have ax := o A (.inl rfl)
  have px (i) (m : i ∈ S) := o (P i) (.inr ⟨i,m,rfl⟩)
  by_cases a : A.Adj B
  · obtain ⟨i,m,u,_⟩ := t x z (ax.mpr (a.symm free)) az
    exact ⟨i,m,iff_of_true a (((px i m).mp u).symm free)⟩
  obtain ⟨i,m,_,v⟩ := t y x ay (fun w ↦ a ((ax.mp w).symm free))
  exact ⟨i,m,iff_of_false a (fun w ↦ v ((px i m).mpr (w.symm free)))⟩

include free in
/-- Along any sequence of rows, some finite selection contains
all the eventual values, even on columns outside the sequence. -/
theorem eventualRows (P : ℕ → Vertex M) :
    ∃ k : ℕ, ∀ B : Vertex M, ∀ v : Prop,
      (∀ᶠ n in atTop, (P n).Adj B ↔ v) → ∃ i ≤ k, (P i).Adj B ↔ v := by
  classical
  let U := Ultrafilter.of (atTop : Filter ℕ)
  obtain ⟨A,h,e⟩ := cluster (fun i ↦ (P i).val) U
  have a := h.limit (fun i ↦ (P i).property)
  obtain ⟨S,t⟩ := finiteRowTest free P ⟨A,a⟩ h
  obtain ⟨k,b⟩ := Finset.exists_le S
  refine ⟨k,fun B v r ↦ ?_⟩
  obtain ⟨F,f⟩ := a.nearContact free B.property
  obtain ⟨n,w,u⟩ := ((e F).and (r.filter_mono (Ultrafilter.of_le _))).exists
  obtain ⟨i,m,g⟩ := t B
  exact ⟨i,b i m,g.symm.trans ((f _ (P n).property w).symm.trans u)⟩

/-- Restrict the row to an arbitrary set of columns. Taking v false
lets the same argument handle increasing chains. -/
def rowOn (T : Set (Vertex M)) (v : Prop) (A : Vertex M) :=
  {B ∈ T | A.Adj B ↔ v}

include free in
theorem stabilizeRows (T : Set (Vertex M)) (v : Prop) (P : ℕ → Vertex M)
    (h : Antitone (fun n ↦ rowOn T v (P n))) :
    ∃ k : ℕ, ∀ n ≥ k, rowOn T v (P n) = rowOn T v (P k) := by
  classical
  obtain ⟨k,t⟩ := eventualRows free P
  refine ⟨k,fun n kn ↦ Set.Subset.antisymm (h kn) ?_⟩
  intro B m
  by_contra bad
  have r : ∀ᶠ j in atTop, (P j).Adj B ↔ ¬ v := by
    filter_upwards [eventually_ge_atTop n] with j hj
    have e : ¬ ((P j).Adj B ↔ v) := fun z ↦ bad (h hj (show B ∈ rowOn T v (P j) from ⟨m.1,z⟩))
    tauto
  obtain ⟨i,ik,u⟩ := t B (¬ v) r
  have e : (P i).Adj B ↔ v := (h ik m).2
  tauto

include free in
/-- Every nonempty family has a minimal restricted row. Neither side
of the incidence relation needs to be finite or closed. -/
theorem minimalRowOn {S : Set (Vertex M)} (ne : S.Nonempty)
    (T : Set (Vertex M)) (v : Prop) :
    ∃ I ∈ S, ∀ Q ∈ S, ¬ rowOn T v Q ⊂ rowOn T v I := by
  classical
  by_contra! bad
  choose next mem lt using fun i : ↥S ↦ bad i.val i.property
  obtain ⟨I,m⟩ := ne
  let p : ℕ → ↥S := Nat.rec ⟨I,m⟩ (fun _ i ↦ ⟨next i,mem i⟩)
  let P (n : ℕ) := (p n).val
  have h : Antitone (fun n ↦ rowOn T v (P n)) :=
    antitone_nat_of_succ_le (fun n ↦ (lt (p n)).1)
  obtain ⟨k,t⟩ := stabilizeRows free T v P h
  exact (lt (p k)).2 (t (k+1) (by omega)).ge

end RACatalog.S0N2.RA79.PageCover.Vertex
