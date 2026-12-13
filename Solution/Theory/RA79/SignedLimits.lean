/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Solution.Theory.RA79.ThinLimits

/-! # Finite row types for signed red neighbourhoods

A difference in red signs forces a triangle completion distinguishing
the rows even without signs. We can therefore test the limiting support
on all possible completions at once.
-/

@[expose] public section
namespace RACatalog.S0N2.RA79.PageCover
open Deletion

variable {X : Type*} {M : code.Rep X} {x y : X}

theorem finiteRedDifference (same : ∀ A, Limit M A → A x → A y) :
    Set.Finite {u | Red (M.L x u) ∧ ¬ Red (M.L y u)} := by
  classical
  by_contra inf
  obtain ⟨A,a⟩ := fromInfinite M inf
  obtain ⟨u,_,⟨p,q⟩,e⟩ := a {x,y}
  exact q ((e y (by simp)).mp (same A a.limit ((e x (by simp)).mpr p)))

/-- Membership and the red signs realized inside each support determine
a row up to finitely many exceptions. -/
theorem finiteSignedDifference
    (same : ∀ A, Limit M A → A x → A y ∧ ∀ d, Red d →
      (∃ u, A u ∧ M.L x u = d) → ∃ v, A v ∧ M.L y v = d) :
    Set.Finite {z | Red (M.L x z) ∧ M.L x z ≠ M.L y z} := by
  classical
  by_contra inf
  obtain ⟨A,a⟩ := fromInfinite M inf
  have fin := finiteRedDifference (M := M) (x := x) (y := y)
    fun B b h ↦ (same B b h).1
  obtain ⟨z,_,⟨r,ne⟩,e⟩ := a (insert x (insert y fin.toFinset))
  have ax := (e x (by simp)).mpr r
  obtain ⟨ay,transfer⟩ := same A a.limit ax
  have s := (e y (by simp)).mp ay
  obtain ⟨u,zu,ux⟩ := Deletion.complete r rfl
  have xu := rev r ux
  have ru : Red (M.L x u) := xu.symm ▸ rr r
  have no : ¬ Red (M.L y u) := fun h ↦ ne (zu.symm.trans (cyc s rfl h (zu.symm ▸ r)).2)
  have au := (e u (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
    (fin.mem_toFinset.mpr ⟨ru,no⟩)))).mpr (reverseRed M (zu.symm ▸ r))
  obtain ⟨v,av,yv⟩ := transfer _ (rr r) ⟨u,au,xu⟩
  obtain ⟨w,_,⟨p,n⟩,t⟩ := a {x,y,u,v}
  have q := (t y (by simp)).mp ay
  have l := (cyc ru rfl p ((t u (by simp)).mp au)).1
  have k := (cyc (rr r) yv q ((t v (by simp)).mp av)).1
  exact n (l.trans (by rw [xu,k]))

/-- No restriction on half-graphs is needed. The colours record the
membership of a vertex in each limiting neighbourhood and its two
possible internal red contacts there. -/
theorem finiteSignedRows (M : code.Rep X) (fin : Set.Finite {A | Limit M A}) :
    ∃ (n : ℕ) (c : X → Fin n), ∀ x y, c x = c y →
      Set.Finite {z | Red (M.L x z) ∧ M.L x z ≠ M.L y z} := by
  classical
  let I := {A | Limit M A}
  let := fin.fintype
  let T := ↥I → Prop × (Fin 5 → Prop)
  let f (x : X) : T := fun A ↦ (A.val x,fun d ↦ ∃ u, A.val u ∧ M.L x u = d.val)
  refine ⟨Fintype.card T,fun x ↦ Fintype.equivFin T (f x),fun x y e ↦ ?_⟩
  have eq : f x = f y := (Fintype.equivFin T).injective e
  apply finiteSignedDifference
  intro A a h
  have k := congrFun eq (⟨A,a⟩ : ↥I)
  refine ⟨(congrArg Prod.fst k).mp h,fun d r ↦ ?_⟩
  exact (congrFun (congrArg Prod.snd k) ⟨d,by unfold Red at r; omega⟩).mp

end RACatalog.S0N2.RA79.PageCover
