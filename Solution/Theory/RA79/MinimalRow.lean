/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Solution.Theory.RA79.EndTargets
import Mathlib.Data.Finset.Max

/-! # Minimizing the high neighbours in one direction -/

@[expose] public section
namespace RACatalog.S0N2.RA79.PageCover.Vertex
open Deletion
variable {X : Type*} {M : code.Rep X} {I Q J H K U A : Vertex M}
  (free : ∀ x y c d, ¬ HalfGraph M x y c d) (fin : EndSetup M)
  (G : Diagram M)

include free fin in
theorem lowEdge (i : I.EndAt 4) (q : Q.EndAt 4) (qi : ¬ Q.Adj I)
    (k : K.EndAt 4) (ik : I.Adj K) : Q.Adj K := by
  by_contra n
  exact independentOutside free fin (show Blue 3 from .inl rfl) q i k
    (fun e ↦ qi (e.symm free)) (fun e ↦ n (e.symm free)) ik

namespace Diagram

include free fin in
private theorem inDirection (i : I.EndAt 4) (s : Prop) :
    ∃ J : Vertex M, J.EndAt 3 ∧ I.Adj J ∧ (G.arrow I J ↔ s) := by
  obtain ⟨J,H,j,h,ij,ih,jh⟩ := pair free fin (show Blue 3 from .inl rfl) i
  by_cases e : G.arrow I J ↔ s
  · exact ⟨J,j,ij,e⟩
  have m := G.cycSign ij ih jh
  exact ⟨H,h,ih,by clear * - m e; tauto⟩

include free fin in
/-- Among lows in the part of I, minimize the high neighbourhood of a
given sign subject to staying inside that of I. -/
theorem minimalRow (i : I.EndAt 4) (s : Prop) :
    ∃ U J : Vertex M, U.EndAt 4 ∧ J.EndAt 3 ∧ ¬ U.Adj I ∧ U.Adj J ∧ I.Adj J ∧
      (G.arrow U J ↔ s) ∧
      ∀ Q : Vertex M, Q.EndAt 4 → ¬ Q.Adj U → ¬ Q.Adj J →
        ∃ H : Vertex M, H.EndAt 3 ∧ Q.Adj H ∧ ¬ H.Adj J ∧ ¬ H.Adj U := by
  classical
  have low := fin.finite _ (br (show Blue 3 from .inl rfl))
  have high := fin.finite _ (show Blue 3 from .inl rfl)
  let N (V : Vertex M) := high.toFinset.filter fun H ↦
    H.EndAt 3 ∧ V.Adj H ∧ (G.arrow V H ↔ s)
  let S := low.toFinset.filter fun V : Vertex M ↦ V.EndAt 4 ∧ ¬ V.Adj I ∧ N V ⊆ N I
  have si : I ∈ S := Finset.mem_filter.mpr
    ⟨low.mem_toFinset.mpr i,i,irreflexive free _,Finset.Subset.refl _⟩
  obtain ⟨U,m,g⟩ := S.exists_min_image (fun U ↦ (N U).card) ⟨_,si⟩
  obtain ⟨u,ui,sub⟩ := (Finset.mem_filter.mp m).2
  obtain ⟨J,j,uj,sign⟩ := G.inDirection free fin u s
  have mem : J ∈ N U := Finset.mem_filter.mpr ⟨high.mem_toFinset.mpr j,j,uj,sign⟩
  refine ⟨U,J,u,j,ui,uj,(Finset.mem_filter.mp (sub mem)).2.2.1,sign,fun Q q qu qj ↦ ?_⟩
  have qi := independentOutside free fin (show Blue 3 from .inl rfl) u q i qu
    (fun r ↦ ui (r.symm free))
  by_contra! fail
  have small : N Q ⊂ N U := by
    constructor
    · intro H l
      obtain ⟨h,qh,e⟩ := (Finset.mem_filter.mp l).2
      have hj := G.sameTargets free fin u q j h qu uj qh (sign.trans e.symm)
      have uh := (fail H h qh hj).symm free
      have t := G.opposite free fin (show Blue 3 from .inl rfl) u h j uh uj hj
      exact Finset.mem_filter.mpr ⟨high.mem_toFinset.mpr h,h,uh,t.trans sign⟩
    intro inc
    exact qj (Finset.mem_filter.mp (inc mem)).2.2.1
  have b := g Q (Finset.mem_filter.mpr
    ⟨low.mem_toFinset.mpr q,q,qi,fun _ w ↦ sub (small.1 w)⟩)
  exact (Nat.not_lt_of_le b) (Finset.card_lt_card small)

theorem labels (ab : I.Adj J) (cd : Q.Adj H)
    (eq : G.arrow I J ↔ G.arrow Q H) : G.label I J = G.label Q H := by
  have r := (G.red _ _).mp ab
  have t := (G.red _ _).mp cd
  unfold arrow at eq
  unfold Red at r t
  omega

include free in
/-- An edge QH inside A fixes the direction of an internal contact
at all sufficiently accurate realizations of Q. -/
theorem forceEdge (qa : Q.Adj A) (ha : H.Adj A) (qh : Q.Adj H) :
    Forces M Q.val (fun x ↦ A.val x ∧ ∃ t, A.val t ∧ M.L x t = G.label Q H) := by
  classical
  obtain ⟨f,c,_,w⟩ := G.sample {A,Q,H}
  rw [← w Q (by simp) H (by simp)]
  obtain ⟨F,t⟩ := observe free (Set.finite_singleton A) Q
  let S := insert (f A) (insert (f H) F)
  refine ⟨S,fun x o e ↦ ?_⟩
  have h := t x (fun m ↦ o (by simp [S,m])) (fun z m ↦ e z (by simp [S,m]))
  have ax := (e _ (by simp [S] : f A ∈ S)).mp
    ((c A (by simp) Q (by simp)).mpr (qa.symm free))
  have hx := (e _ (by simp [S] : f H ∈ S)).mp
    ((c H (by simp) Q (by simp)).mpr (qh.symm free))
  refine ⟨(h A (by simp)).mpr qa,_,(c H (by simp) A (by simp)).mpr ha,?_⟩
  have red (I J) (i : I ∈ ({A,Q,H} : Finset (Vertex M))) (j : J ∈ ({A,Q,H} : Finset (Vertex M)))
      (u : I.Adj J) : Red (M.L (f I) (f J)) := (w I i J j).symm ▸ (G.red I J).mp u
  have r := red H A (by simp) (by simp) ha
  have eq := (cyc r rfl hx ax).1.trans
    (cyc r rfl (red H Q (by simp) (by simp) (qh.symm free))
      (red A Q (by simp) (by simp) (qa.symm free))).1.symm
  exact (rev (red H Q (by simp) (by simp) (qh.symm free)) eq).trans
    (rev (red H Q (by simp) (by simp) (qh.symm free)) rfl).symm

include free fin in
/-- In the source part of a minimal row, every low vertex has a
forced internal contact in the middle of the prescribed direction. -/
theorem forceRow (u : U.EndAt 4) (j : J.EndAt 3) (a : Mid U J A 3)
    (minim : ∀ Q : Vertex M, Q.EndAt 4 → ¬ Q.Adj U → ¬ Q.Adj J →
      ∃ H : Vertex M, H.EndAt 3 ∧ Q.Adj H ∧ ¬ H.Adj J ∧ ¬ H.Adj U)
    (q : Q.EndAt 4) (qu : ¬ Q.Adj U) :
    Forces M Q.val (fun x ↦ A.val x ∧ ∃ t, A.val t ∧ M.L x t = G.label U J) := by
  have blue : Blue 3 := .inl rfl
  have qa := a.sameEnd free blue q qu
  by_cases qj : Q.Adj J
  · obtain ⟨D,d,qd,jd⟩ := triangle free fin blue q j qj
    have eq := G.opposite free fin (show Blue 4 from .inr rfl) j q u (qj.symm free)
      (a.left.symm free) qu
    have s := G.cycSign qj qd jd
    have t := G.reverse qd
    have e := G.reverse qj
    have w := G.reverse a.left
    have z := G.labels (qd.symm free) a.left (by clear * - eq s t e w; tauto)
    obtain ⟨F,f⟩ := G.forceInternal free a.centre.cover qj qa (qd.symm free) (jd.symm free)
    rw [← z]
    exact ⟨F,f⟩
  obtain ⟨H,h,qh,hj,hu⟩ := minim Q q qu qj
  have ha := a.covers free hu hj
  rw [← G.labels qh a.left (G.alignment free fin blue u q j h a.left qh qu hj)]
  exact G.forceEdge free qa ha qh

end Diagram
end RACatalog.S0N2.RA79.PageCover.Vertex
