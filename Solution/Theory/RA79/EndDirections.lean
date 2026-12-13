/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Solution.Theory.RA79.HalfGraphCases

/-! # Internal directions forced by triangles of ends -/

@[expose] public section
namespace RACatalog.S0N2.RA79.PageCover.Vertex
open Deletion
variable {X : Type*} {M : code.Rep X} {A B C D U : Vertex M} {b d e : ℕ}

theorem EndInside.fixed (i : EndInside A C b d) (r : Red d) (s : Red e)
    (k : EndForces M A.val (C.InternalAt e) b) : d = e := by
  obtain ⟨x,_,⟨⟨_,z,cz,xz⟩,h⟩,_⟩ := EndFrom.meet i k ∅
  exact xz.symm.trans (h.sign s cz (xz.symm ▸ r))

namespace EndDiagram
variable (G : EndDiagram M) (all : EndReflection M)
include all

/-- A triangle forces the direction of a witness in the third support
even for ordinary representatives of the centre. -/
theorem witnessInside (a : A.IsEnd) (l : B.IsEnd) (h : D.IsEnd)
    (cover : ∀ x, U.val x ∨ B.val x ∨ C.val x)
    (ab : A.Adj B) (da : D.Adj A) (db : D.Adj B) :
    Forces M A.val (fun x ↦ B.val x → ∃ p, C.val p ∧ M.L x p = G.label D A) := by
  classical
  obtain ⟨f,c,_,w⟩ := G.sample {D,B,A} (by
    simp only [Finset.mem_insert,Finset.mem_singleton]; rintro i (rfl|rfl|rfl) <;> assumption)
  rw [← w D (by simp) A (by simp)]
  have small := U.property.finiteExceptions
  let S := insert (f D) (insert (f B) small.toFinset)
  refine ⟨S,fun x o e hit ↦ ?_⟩
  have ext : External M U.val x := by
    by_contra n
    exact o (by simp [S,n])
  have ba := ab.endSymm all a l
  have r := (G.red h a).mp da
  have rb := (G.red h l).mp db
  have bu := (G.red l a).mp ba
  rw [← w D (by simp) A (by simp)] at r
  rw [← w D (by simp) B (by simp)] at rb
  rw [← w B (by simp) A (by simp)] at bu
  have dx := (e _ (by simp [S] : f D ∈ S)).mp ((c D (by simp) A (by simp)).mpr da)
  have bx := (e _ (by simp [S] : f B ∈ S)).mp ((c B (by simp) A (by simp)).mpr ba)
  have same := (cyc rb rfl dx bx).1.trans (cyc rb rfl r bu).1.symm
  obtain ⟨p,ap,q⟩ := ext _ r
  have bp : ¬ B.val p := by
    intro m
    obtain ⟨d,rd,g⟩ := B.property.allFrom.block x hit
    have n := g p m
    have u := g _ ((c D (by simp) B (by simp)).mpr db)
    have z := rev r same
    unfold Red at rd r
    omega
  exact ⟨p,((cover p).resolve_left ap).resolve_left bp,q⟩

omit all in
theorem forceWitness (f : EndAgreement M) (a : A.IsEnd) (l : B.IsEnd) (h : D.IsEnd)
    (cover : ∀ x, U.val x ∨ B.val x ∨ C.val x)
    (ab : A.Adj B) (da : D.Adj A) (db : D.Adj B) :
    Forces M A.val (fun x ↦ ∃ p, C.val p ∧ M.L x p = G.label D A) := by
  obtain ⟨F,g⟩ := (G.witnessInside f.reflect a l h cover ab da db).both
    (observeEnds f (Set.toFinite ({B} : Set (Vertex M))) (by simpa) A)
  exact ⟨F,fun x o e ↦ (g x o e).1 (((g x o e).2 B (by simp)).mpr ab)⟩

omit all in
/-- For ordinary samples it suffices that A can be realized inside C. -/
theorem ordinaryInternal (f : EndAgreement M) (a : A.IsEnd) (l : B.IsEnd) (h : D.IsEnd)
    (cover : ∀ x, U.val x ∨ B.val x ∨ C.val x)
    (ab : A.Adj B) (ac : A.Adj C) (da : D.Adj A) (db : D.Adj B) :
    A.Inside C (G.label D A) := by
  classical
  obtain ⟨F,f⟩ := G.forceWitness f a l h cover ab da db
  intro T
  obtain ⟨x,o,c,t⟩ := ac (F ∪ T)
  exact ⟨x,fun m ↦ o (Finset.mem_union_right _ m),
    ⟨c,f x (fun m ↦ o (Finset.mem_union_left _ m)) (fun z m ↦ t z (Finset.mem_union_left _ m))⟩,
    fun z m ↦ t z (Finset.mem_union_right _ m)⟩

theorem forceInternal (k : Blue b) (a : A.EndAt b) (l : B.IsEnd) (h : D.IsEnd)
    (cover : ∀ x, U.val x ∨ B.val x ∨ C.val x)
    (ab : A.Adj B) (ca : C.Adj A) (da : D.Adj A) (db : D.Adj B) :
    EndForces M A.val (C.InternalAt (G.label D A)) b := by
  apply EndForces.pair (From.forceEnd ca all k)
  obtain ⟨F,f⟩ := G.witnessInside all (a.isEnd k) l h cover ab da db
  have ba := ab.endSymm all (a.isEnd k) l
  have v : EndForces M A.val (fun x ↦ B.val x → ∃ p, C.val p ∧ M.L x p = G.label D A) b :=
    ⟨F,fun x o t ↦ f x o (fun z m ↦ (t z m).1)⟩
  obtain ⟨E,t⟩ := v.pair (From.forceEnd ba all k)
  exact ⟨E,fun x o u ↦ (t x o u).1 (t x o u).2⟩

theorem internal (k : Blue b) (a : A.EndAt b) (l : B.IsEnd) (h : D.IsEnd)
    (cover : ∀ x, U.val x ∨ B.val x ∨ C.val x)
    (ab : A.Adj B) (ca : C.Adj A) (da : D.Adj A) (db : D.Adj B) :
    EndInside A C b (G.label D A) :=
  (G.forceInternal all k a l h cover ab ca da db).sample a

include G in
theorem independentLeaves (k : Blue b) (a : A.EndAt b) (l : B.IsEnd) (h : D.IsEnd)
    (cover : ∀ x, A.val x ∨ B.val x ∨ C.val x)
    (swap : ∀ x, A.val x ∨ D.val x ∨ C.val x)
    (ab : A.Adj B) (ca : C.Adj A) (ad : A.Adj D) : ¬ B.Adj D := by
  intro bd
  have i := a.isEnd k
  have ba := ab.endSymm all i l
  have da := ad.endSymm all i h
  have u := G.internal all k a h l swap ad ca ba bd
  have v := G.forceInternal all k a l h cover ab ca da (bd.endSymm all l h)
  have eq := u.fixed ((G.red l i).mp ba) ((G.red h i).mp da) v
  have s := G.cycSign i l h ab ad bd
  have x := G.reverse i l ab
  have y := G.reverse i h ad
  unfold arrow at x y s
  rw [eq] at x
  tauto

end EndDiagram
end RACatalog.S0N2.RA79.PageCover.Vertex
