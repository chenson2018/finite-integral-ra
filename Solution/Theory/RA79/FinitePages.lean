/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Solution.Theory.RA79.LimitCells
public import Solution.Theory.RA79.GapRoot

/-! # Edges with finitely many cyclic completions at almost every vertex -/

@[expose] public section
namespace RACatalog.S0N2.RA79.PageCover
open Deletion
variable {X : Type*} {M : code.Rep X} {x y t : X} {d : ℕ}

/-- On a directed path every page of the first edge misses the far end. -/
theorem pageMisses (r : Red d) (p : M.L x t = d) (q : M.L t y = d) {z : X}
    (h : Page M x t z) : ¬ Red (M.L y z) :=
  comparable M r q (cyc r p h.1 h.2).2

/-- Equal membership on the limits and equal labels on a test force
a finite nonempty set of pages disjoint from the test. -/
theorem finitePagesAt (same : ∀ A, Limit M A → (A x ↔ A y))
    (E : Finset X) (agree : ∀ u ∈ E, M.L x u = M.L y u) (ne : x ≠ y)
    (r : Red d) : ∃ t ∉ E, M.L x t = d ∧ Set.Finite {u | Page M x t u} ∧
      ∀ u ∈ E, ¬ Page M x t u := by
  have blue : ¬ Red (M.L x y) := by
    intro h
    obtain ⟨C,c,i,j⟩ := privateEnd h (.inl rfl)
    exact j ((same C c.limit).mp i)
  obtain ⟨t,p,q⟩ := redPath M r ne (fun e ↦ blue (e.symm ▸ r))
  refine ⟨t,fun m ↦ ?_,p,?_,fun u m h ↦ pageMisses r p q h ?_⟩
  · have e := p.symm.trans ((agree _ m).trans (rev r q))
    unfold Red at r
    omega
  · apply (finiteRedDifference (x := x) (y := y) (M := M) (fun A a ↦ (same A a).mp)).subset
    exact fun _ h ↦ ⟨h.1,pageMisses r p q h⟩
  rw [← agree _ m]
  exact h.1

/-- Finiteness of the unsigned limits alone suffices, even with half-graphs.
Outside a finite exceptional set both signs work, with the other endpoint
and every completion avoiding the prescribed finite sample. -/
theorem cofiniteFinitePages (fin : Set.Finite {A | Limit M A}) (E : Finset X) :
    Set.Finite {x | ¬ ∀ d, Red d → ∃ t ∉ E, M.L x t = d ∧
      Set.Finite {u | Page M x t u} ∧ ∀ u ∈ E, ¬ Page M x t u} := by
  classical
  let I := {A | Limit M A}
  let := fin.fintype
  let f (x : X) : (↥I → Prop) × (↥E → Fin 5) :=
    (fun A ↦ A.val x,fun u ↦ ⟨_,M.lt x u.val⟩)
  apply Set.Finite.of_finite_image (Set.toFinite _) (f := f)
  intro x h y _ e
  by_contra ne
  exact h fun _ r ↦ finitePagesAt (fun A a ↦ iff_of_eq
    (congrArg (fun z ↦ z.1 ⟨A,a⟩) e)) E
    (fun u m ↦ congrArg (fun z ↦ (z.2 ⟨u,m⟩).val) e) ne r

theorem finiteFlat (fin : Set.Finite {A | Limit M A}) :
    Set.Finite {x | IntervalEdge.Flat M x} := by
  apply (cofiniteFinitePages fin ∅).subset
  intro x flat all
  obtain ⟨t,_,p,f,_⟩ := all 1 (.inl rfl)
  obtain ⟨y,q,u⟩ := Deletion.complete (.inl rfl) p
  exact (IntervalEdge.rectangle flat (.inl rfl) p (rev (.inl rfl) u)
    (reverseRed M (.inl q))).pages (.inl rfl) |>.1 f

end RACatalog.S0N2.RA79.PageCover
