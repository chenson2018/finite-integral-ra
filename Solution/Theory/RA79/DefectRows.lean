/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Solution.Theory.RA79.IsolatedRows

/-! # Limits missing one point of a blue chain -/

@[expose] public section
namespace RACatalog.S0N2.RA79.PageCover
open Deletion

/-- Successive limits agree with the reference set on all earlier defects.
After thinning, symmetry gives agreement at later defects as well. -/
theorem defectRows {X : Type*} {M : code.Rep X} {C : X → Prop}
    {S : X → (X → Prop) → Prop} (free : ∀ x y c e, ¬ HalfGraph M x y c e)
    (supply : ∀ F : Finset X, ∃ h D, S h D ∧ Limit M D ∧ C h ∧ ¬ D h ∧
      ∀ t ∈ F, C t ↔ D t) :
    ∃ (x : ℕ → X) (P : ℕ → X → Prop), BlueChain M x ∧
      (∀ i, S (x i) (P i)) ∧ ∀ i j, P i (x j) ↔ i ≠ j := by
  classical
  let good (z : X × (X → Prop)) := S z.1 z.2 ∧ Limit M z.2 ∧ C z.1 ∧ ¬ z.2 z.1
  let rel (z w : X × (X → Prop)) := w.2 z.1
  have step (F : Finset (X × (X → Prop))) (g : ∀ z ∈ F, good z) :
      ∃ w, good w ∧ ∀ z ∈ F, rel z w := by
    obtain ⟨h,D,s,l,c,d,a⟩ := supply (F.image Prod.fst)
    exact ⟨(h,D),⟨s,l,c,d⟩,fun z m ↦
      (a _ (Finset.mem_image_of_mem _ m)).mp (g z m).2.2.1⟩
  obtain ⟨z,g,r⟩ := exists_seq_of_forall_finset_exists good rel step
  let color (i j : ℕ) : Fin 5 × Prop :=
    (⟨M.L (z i).1 (z j).1,M.lt _ _⟩,(z i).2 (z j).1)
  obtain ⟨k,⟨l,b⟩,inc,hom⟩ := thin color
  let x (i) := (z (k i)).1
  let P (i) := (z (k i)).2
  have label (i j) (lt : i < j) : M.L (x i) (x j) = l.val :=
    congrArg (fun q : Fin 5 × Prop ↦ q.1.val) (hom i j lt)
  have u (i j) (lt : i < j) : P j (x i) := r _ _ (inc lt)
  have v (i j) (lt : i < j) : P i (x j) ↔ b :=
    (congrArg Prod.snd (hom i j lt)).to_iff
  have hb := (symmetricRows free P x (fun i ↦ (g (k i)).2.1) True b
    (fun i j lt ↦ iff_true_intro (u i j lt)) v).mp trivial
  have diag (i) : ¬ P i (x i) := (g (k i)).2.2.2
  have nz : l.val ≠ 0 := by
    intro n
    have same := (M.eq_zero_iff _ _).mp ((label 0 1 (by decide)).trans n)
    exact diag 1 (same ▸ u 0 1 (by decide))
  have nr : ¬ Red l.val := fun t ↦ comparable M t (label 0 1 (by decide))
    (label 0 2 (by decide)) (by rw [label 1 2 (by decide)]; exact t)
  refine ⟨x,P,⟨_,by unfold Red at nr; omega,label⟩,fun i ↦ (g (k i)).1,fun i j ↦ ?_⟩
  rcases lt_trichotomy i j with h|rfl|h
  · exact iff_of_true ((v i j h).mpr hb) h.ne
  · simp [diag]
  exact iff_of_true (u j i h) h.ne'

end RACatalog.S0N2.RA79.PageCover
