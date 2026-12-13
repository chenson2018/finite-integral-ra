/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Solution.Theory.RA79.IsolatedRows
import Solution.Theory.RA79.Aligned
import Solution.Theory.RA79.MiddleBounds

/-! # A return middle at an extreme must see the corresponding endpoint -/

@[expose] public section
namespace RACatalog.S0N2.RA79.PageCover
open Deletion
variable {X : Type*} {M : code.Rep X} {A B C : X → Prop}
  (supply : ∀ F : Finset X, ∃ l h w, Return M F l h w ∧ ∀ x ∈ F,
    ((A x ↔ Red (M.L x l)) ∧ (B x ↔ Red (M.L x h))) ∧ (C x ↔ Red (M.L x w)))

include supply in
theorem middleEdge : ∃ u v, C u ∧ C v ∧ M.L u v = 1 := by
  classical
  have returns := supply
  choose l h w ret agree using returns
  have : Nonempty X := ⟨w ∅⟩
  obtain ⟨P,sample⟩ := frameOfReturns M l h w ret
  obtain ⟨u,v,_,_,pu,pv,_,_,uv,_⟩ :=
    separatorMatching M P.forward.cover P.forward.low P.forward.high P.forward.cut P.wall
  obtain ⟨D,sub,e⟩ := sample {u,v}
  have hit (x) (m : x ∈ ({u,v} : Finset X)) (p : P.W x) : C x :=
    (agree D x (sub m)).2.mpr (by rw [e x m]; exact P.fw x p)
  have cu := hit u (by simp) pu
  have cv := hit v (by simp) pv
  exact ⟨u,v,cu,cv,uv⟩

include supply in
/-- A red edge in the limiting separator fixes the sign at its head
for all accurate realizers, including those at the extreme. -/
private theorem middleExtreme {b : ℕ} (blue : Blue b) (endC : EndLimit M C b)
    (F : Finset X) :
    ∃ z ∉ F, (∀ x ∈ F, C x ↔ Red (M.L x z)) ∧
      (b = 4 → A z) ∧ (b = 3 → B z) := by
  classical
  obtain ⟨u,v,cu,cv,uv⟩ := middleEdge supply
  have : Nonempty X := ⟨u⟩
  obtain ⟨G,g⟩ := window M {u,v}
  have mu : u ∈ G := g.sub (by simp)
  have mv : v ∈ G := g.sub (by simp)
  obtain ⟨z,out,t⟩ := endC (F ∪ G)
  have rz (x) (m : x ∈ G) := t x (Finset.mem_union_right _ m)
  have vz := (redTriangle M uv ((rz u mu).1.mp cu) ((rz v mv).1.mp cv)).1
  obtain ⟨i,j,k,r,a⟩ := supply (insert z G)
  have rw' (x) (m : x ∈ G) := (a x (Finset.mem_insert_of_mem m)).2
  have rv := (rw' v mv).mp cv
  have vk := (redTriangle M uv ((rw' u mu).mp cu) rv).1
  have kz := g.bound (smallerReturn r (Finset.subset_insert _ _)) v (by simp)
    rv z (vz.trans vk.symm) b blue (fun x m ↦ (rz x m).2)
  have m := Finset.mem_insert_self z G
  refine ⟨z,fun u ↦ out (Finset.mem_union_left _ u),
    fun x u ↦ (t x (Finset.mem_union_left _ u)).1,fun low ↦ ?_,fun high ↦ ?_⟩
  · apply (a z m).1.1.mpr
    by_contra n
    exact tri (.inl rfl) (flip M (.inr rfl) (kz.trans low)) r.down
      (flip M (.inr rfl) ((r.low z m).resolve_left n))
  apply (a z m).1.2.mpr
  by_contra n
  exact tri (.inl rfl) r.up (kz.trans high) ((r.high z m).resolve_left n)

include supply in
theorem notLowMiddle (miss : ¬ From M C A) :
    ¬ EndLimit M C 4 := by
  intro low
  apply miss
  intro F
  obtain ⟨z,o,t,a,_⟩ := middleExtreme supply (.inr rfl) low F
  exact ⟨z,o,a rfl,t⟩

include supply in
theorem notHighMiddle (miss : ¬ From M C B) :
    ¬ EndLimit M C 3 := by
  intro high
  apply miss
  intro F
  obtain ⟨z,o,t,_,b⟩ := middleExtreme supply (.inl rfl) high F
  exact ⟨z,o,b rfl,t⟩

end RACatalog.S0N2.RA79.PageCover
