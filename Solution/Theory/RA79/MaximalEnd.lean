/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Solution.Theory.RA79.HalfGraphCases
import Mathlib.Order.Zorn

/-! # Maximal restricted neighbourhoods among ends with two prescribed contacts -/

@[expose] public section
namespace RACatalog.S0N2.RA79.PageCover.Vertex
open Filter
variable {X : Type*} {M : code.Rep X} {J K : Vertex M} {b : ℕ}

/-- Positive contacts survive clustering in the first argument of adjacency.
The columns need not be ends. -/
theorem maximalEndRow {S : Set (Vertex M)}
    (shape : ∀ E, E ∈ S ↔ E.EndAt b ∧ E.Adj J ∧ E.Adj K)
    (ne : S.Nonempty) (T : Set (Vertex M)) :
    ∃ I ∈ S, ∀ Q ∈ S, (∀ F ∈ T, I.Adj F → Q.Adj F) → ∀ F ∈ T, Q.Adj F → I.Adj F := by
  classical
  let row (E : Vertex M) := {F ∈ T | E.Adj F}
  let R := row '' S
  have bound (c : Set (Set (Vertex M))) (sub : c ⊆ R) (h : IsChain (· ⊆ ·) c)
      (n : c.Nonempty) : ∃ ub ∈ R, ∀ s ∈ c, s ⊆ ub := by
    have : Nonempty c := n.to_subtype
    have : IsDirectedOrder c := ⟨h.directedOn.directed_val⟩
    choose E mem eq using fun i : c ↦ show ∃ E ∈ S, row E = i.val from sub i.property
    have p (i : c) := (shape _).mp (mem i)
    let U := Ultrafilter.of (atTop : Filter c)
    obtain ⟨A,_,test⟩ := cluster (fun i ↦ (E i).val) U
    have e : EndLimit M A b := by
      intro G
      obtain ⟨i,t⟩ := (test G).exists
      obtain ⟨z,o,w⟩ := (p i).1 G
      exact ⟨z,o,fun x m ↦ ⟨(t x m).trans (w x m).1,(w x m).2⟩⟩
    let I : Vertex M := ⟨A,e.limit⟩
    have keep (F : Vertex M) (a : ∀ᶠ i in atTop, (E i).Adj F) : I.Adj F := by
      intro G
      obtain ⟨i,t,u⟩ := ((test G).and (a.filter_mono (Ultrafilter.of_le _))).exists
      obtain ⟨z,o,v,w⟩ := u G
      exact ⟨z,o,v,fun x m ↦ (t x m).trans (w x m)⟩
    have m : I ∈ S := (shape _).mpr ⟨e,keep J (.of_forall fun i ↦ (p i).2.1),
      keep K (.of_forall fun i ↦ (p i).2.2)⟩
    refine ⟨row I,⟨I,m,rfl⟩,?_⟩
    intro s hs F f
    let j : c := ⟨s,hs⟩
    have hit (i : c) (l : j ≤ i) : F ∈ row (E i) := by rw [eq]; exact l f
    exact ⟨(hit j le_rfl).1,keep F ((eventually_ge_atTop j).mono fun i l ↦ (hit i l).2)⟩
  obtain ⟨E,m⟩ := ne
  obtain ⟨_,_,⟨I,i,rfl⟩,maxi⟩ := zorn_subset_nonempty R bound _ ⟨E,m,rfl⟩
  refine ⟨I,i,fun Q q inc F f a ↦ ?_⟩
  have le : row I ⊆ row Q := fun H h ↦ ⟨h.1,inc H h.1 h.2⟩
  exact (maxi (show row Q ∈ R from ⟨Q,q,rfl⟩) le (show F ∈ row Q from ⟨f,a⟩)).2

end RACatalog.S0N2.RA79.PageCover.Vertex
