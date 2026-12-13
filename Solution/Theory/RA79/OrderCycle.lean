/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Solution.Theory.RA79.EndSetup

/-! # No cyclic ascent through independent limits -/

@[expose] public section
namespace RACatalog.S0N2.RA79.PageCover.Vertex
open Deletion
variable {X : Type*} {M : code.Rep X}

/-- Independent limits cannot interpolate every step of a finite cycle in blue. -/
theorem noAscent (free : ∀ x y c e, ¬ HalfGraph M x y c e)
    {ι : Type*} [Finite ι] [Nonempty ι]
    (A : ι → Vertex M) (f : ι → X) (next : ι → ι)
    (miss : ∀ i j, ¬ (A i).Adj (A j))
    (realize : ∀ i, From M (A i).val
      (fun a ↦ M.L (f i) a = 3 ∧ M.L a (f (next i)) = 3)) : False := by
  classical
  let := Fintype.ofFinite ι
  have pick (S : Finset ι) : ∃ g : ι → X,
      (∀ i ∈ S, Observes (Set.range A) (A i) (g i) ∧ M.L (f i) (g i) = 3 ∧
        M.L (g i) (f (next i)) = 3) ∧
      ∀ i ∈ S, ∀ j ∈ S, ¬ Red (M.L (g i) (g j)) := by
    induction S using Finset.induction_on with
    | empty => exact ⟨f, by simp⟩
    | @insert i S out ih =>
      obtain ⟨g,c,r⟩ := ih
      obtain ⟨F,test⟩ := observe free (Set.finite_range A) (A i)
      obtain ⟨x,o,h,t⟩ := realize i (F ∪ S.image g)
      have cx := test x (fun m ↦ o (Finset.mem_union_left _ m))
        (fun y m ↦ t y (Finset.mem_union_left _ m))
      have nr (j) (m : j ∈ S) : ¬ Red (M.L (g j) x) := fun red ↦
        miss j i (((c j m).1 _ (Set.mem_range_self i)).mp
          ((t _ (Finset.mem_union_right _ (Finset.mem_image_of_mem g m))).mpr red))
      let u := Function.update g i x
      have ui : u i = x := Function.update_self _ _ _
      have eq (j) (m : j ∈ S) : u j = g j :=
        Function.update_of_ne (show j ≠ i from fun e ↦ out (e ▸ m)) _ _
      refine ⟨u,?_,?_⟩
      · intro j m
        rcases Finset.mem_insert.mp m with rfl|m
        · rw [ui]
          exact ⟨cx,h⟩
        rw [eq j m]
        exact c j m
      intro j m k n
      rcases Finset.mem_insert.mp m with rfl|mj <;> rcases Finset.mem_insert.mp n with rfl|n
      · rw [M.L_self]
        unfold Red
        omega
      · rw [ui,eq k n]
        exact fun e ↦ nr k n (reverseRed M e)
      · rw [ui,eq j mj]
        exact nr j mj
      rw [eq j mj,eq k n]
      exact r j mj k n
  obtain ⟨g,c,r⟩ := pick Finset.univ
  simp only [Finset.mem_univ, forall_const] at c r
  have up (i) := step M (.inl rfl) (c i).2.2 (c (next i)).2.1 (r i (next i))
  -- A representative with the most predecessors cannot have a successor.
  let pred (i) := Finset.univ.filter fun j ↦ M.L (g j) (g i) = 3
  have best (S : Finset ι) : ∃ i, ∀ j ∈ S, (pred j).card ≤ (pred i).card := by
    induction S using Finset.induction_on with
    | empty => exact ⟨Classical.arbitrary ι,by simp⟩
    | @insert i S _ ih =>
      obtain ⟨j,h⟩ := ih
      rcases le_total (pred i).card (pred j).card with e|e
      · exact ⟨j,(Finset.forall_mem_insert _ _ _).mpr ⟨e,h⟩⟩
      exact ⟨i,(Finset.forall_mem_insert _ _ _).mpr ⟨le_rfl,fun k m ↦ (h k m).trans e⟩⟩
  obtain ⟨i,top⟩ := best Finset.univ
  have sub : pred i ⊂ pred (next i) := by
    constructor
    · intro j m
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        step M (.inl rfl) (Finset.mem_filter.mp m).2 (up i) (r j _)⟩
    intro h
    have bad := (Finset.mem_filter.mp (h (Finset.mem_filter.mpr
      ⟨Finset.mem_univ i,up i⟩))).2
    rw [M.L_self] at bad
    contradiction
  exact Nat.not_lt_of_le (top _ (Finset.mem_univ (next i))) (Finset.card_lt_card sub)

end RACatalog.S0N2.RA79.PageCover.Vertex
