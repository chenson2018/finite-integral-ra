/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Solution.Theory.RA79.EndTest

/-! # Extreme neighbours avoiding a prescribed internal direction -/

@[expose] public section
namespace RACatalog.S0N2.RA79.PageCover.Vertex
open Deletion Filter
variable {X : Type*} {M : code.Rep X} {d : ℕ}
  (free : ∀ x y c e, ¬ HalfGraph M x y c e) (fin : Set.Finite {S | Limit M S})

theorem signedExtreme {b : ℕ} (blue : Blue b) (a : X) (r : Red d) :
    ∃ Q : Vertex M, Q.EndAt b ∧ Q.val a ∧ ∀ F : Finset X,
      ∃ x ∉ F, M.L x a = d ∧ ∀ t ∈ F, (Q.val t ↔ Red (M.L t x)) ∧
        (Red (M.L t x) ∨ M.L t x = b) := by
  classical
  choose z hit side using extreme M (rr r) blue a
  let U := Ultrafilter.of (atTop : Filter (Finset X))
  obtain ⟨Q,_,test⟩ := cluster (fun F t ↦ Red (M.L t (z F))) U
  have pick (F : Finset X) :
      ∃ G, z G ∉ F ∧ ∀ t ∈ F, (Q t ↔ Red (M.L t (z G))) ∧
        (Red (M.L t (z G)) ∨ M.L t (z G) = b) := by
    have sub : ∀ᶠ G in (U : Filter (Finset X)), F ⊆ G :=
      (eventually_ge_atTop F).filter_mono (Ultrafilter.of_le _)
    obtain ⟨G,s,e⟩ := (sub.and (test F)).exists
    refine ⟨G,fun m ↦ ?_,fun t h ↦ ⟨e t h,side G t (s h)⟩⟩
    have := side G _ (s m)
    rw [M.L_self] at this
    unfold Red at this
    omega
  have q : EndLimit M Q b := by
    intro F
    obtain ⟨G,t⟩ := pick F
    exact ⟨_,t⟩
  obtain ⟨G,_,e⟩ := pick {a}
  refine ⟨⟨Q,q.limit⟩,q,(e a (by simp)).1.mpr ((hit G).symm ▸ rr r),fun F ↦ ?_⟩
  obtain ⟨H,o,g⟩ := pick F
  exact ⟨_,o,(rev (rr r) (hit H)).trans (rd r),g⟩

theorem signedEnd {b : ℕ} (blue : Blue b) (a : X) (r : Red d) :
    ∃ Q : Vertex M, Q.EndAt b ∧ Q.val a ∧ From M Q.val (fun x ↦ M.L x a = d) := by
  obtain ⟨Q,q,u,h⟩ := signedExtreme (M := M) blue a r
  refine ⟨Q,q,u,fun F ↦ ?_⟩
  obtain ⟨x,o,e,t⟩ := h F
  exact ⟨x,o,e,fun y m ↦ (t y m).1⟩

include free fin in
theorem extremeInternal (A : Vertex M) {d : ℕ} (r : Red d) :
    ∃ Q : Vertex M, Q.EndAt 4 ∧ Q.Adj A ∧
      ¬ Forces M Q.val (fun x ↦ A.val x ∧ ∃ t, A.val t ∧ M.L x t = d) := by
  classical
  by_contra! bad
  have avoid (Q : Vertex M) : ∃ F : Finset X, Q.Internal A d →
      ¬ ∃ a ∉ F, (Cell M A.val a ∧ Q.val a ∧ ∃ t, Q.val t ∧ M.L a t = d) ∧
        ∀ y ∈ F, A.val y ↔ Red (M.L y a) := by
    by_cases h : Q.Internal A d
    · have n : ¬ A.Internal Q d := fun k ↦ Internal.opposed free k h r
      exact (not_forall.mp n).imp fun _ g _ ↦ g
    exact ⟨∅,fun g ↦ (h g).elim⟩
  choose F avoidF using avoid
  let : Fintype (Vertex M) := fin.fintype
  obtain ⟨a,o,c,e⟩ := (A.property.cellTest free fin).fromLimit A.property
    (Finset.univ.biUnion F)
  obtain ⟨Q,q,qa,f⟩ := signedEnd (M := M) (.inr rfl) a r
  obtain ⟨G,g⟩ := bad Q q (Adj.symm free ((c.2 _ Q.property).mp qa))
  obtain ⟨H,h⟩ := Q.property.cellTest free fin
  have i : Q.Internal A d := by
    intro E
    obtain ⟨x,u,v⟩ := Q.property (G ∪ H ∪ E)
    exact ⟨x,fun m ↦ u (by simp [m]),
      ⟨h x (fun m ↦ u (by simp [m])) (fun y m ↦ v y (by simp [m])),
       g x (fun m ↦ u (by simp [m])) (fun y m ↦ v y (by simp [m]))⟩,
      fun y m ↦ v y (by simp [m])⟩
  have sub : F Q ⊆ Finset.univ.biUnion F := fun _ m ↦
    Finset.mem_biUnion.mpr ⟨Q,Finset.mem_univ _,m⟩
  apply avoidF Q i
  refine ⟨a,fun m ↦ o (sub m),⟨c,qa,?_⟩,fun y m ↦ e y (sub m)⟩
  have errors := c.finiteErrors free
  obtain ⟨x,u,xa,v⟩ := f (G ∪ errors.toFinset)
  obtain ⟨ax,p,ap,xp⟩ := g x (fun m ↦ u (Finset.mem_union_left _ m))
    (fun y m ↦ v y (Finset.mem_union_left _ m))
  obtain ⟨t,at',tx⟩ := Deletion.complete r xa
  have out : ¬ A.val t := by
    intro at₁
    obtain ⟨b,b',miss⟩ := A.property.allFrom.block x ax
    have := miss p ap
    have := miss t at₁
    have := rev r tx
    unfold Red at b' r
    omega
  have err := errors.mem_toFinset.mpr (show ¬ (A.val t ↔ Red (M.L a t)) from
    fun l ↦ out (l.mpr (at'.symm ▸ r)))
  exact ⟨t,(v t (Finset.mem_union_right _ err)).mpr (tx.symm ▸ r),at'⟩

end RACatalog.S0N2.RA79.PageCover.Vertex
