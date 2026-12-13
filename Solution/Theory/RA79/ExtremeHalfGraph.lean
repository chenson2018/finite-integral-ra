/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Solution.Theory.RA79.ForcedNonaligned

/-! # A forced half-graph with an extreme chain and prescribed finite tests -/

@[expose] public section
namespace RACatalog.S0N2.RA79
open Cslib.RelationAlgebra Deletion PageCover
variable {X : Type*} {M : code.Rep X} {A B : X → Prop} {b : ℕ}

/-- A samples inside B while B samples outside A. One of those two
choices is possible with all blue comparisons to old points fixed. -/
def ExtremeAsymmetry (M : code.Rep X) (A B : X → Prop) (b : ℕ) :=
  (EndFrom M A B b ∧ From M B (fun z ↦ ¬ A z)) ∨
  (From M A B ∧ EndFrom M B (fun z ↦ ¬ A z) b)

theorem forcedExtremeAsymmetry [Nonempty X] (M : code.Rep X) :
    ∃ A B b, Blue b ∧ ExtremeAsymmetry M A B b := by
  by_contra bad
  apply not_endAgreement M
  constructor
  · intro A B b h
    by_contra n
    unfold Forces at n
    push Not at n
    have s : From M B (fun z ↦ ¬ A z) := by
      intro F
      obtain ⟨z,o,t,q⟩ := n F
      exact ⟨z,o,q,t⟩
    obtain ⟨x,y,r,k,c,d,F,G,t,p,u⟩ := Samples.asymmetric h s.samples
    have e := (p 1).1 _ (u 0 1 (by decide)).1.1
    rw [(t.chains 0 1 (by decide)).1] at e
    have := t.first
    unfold Red at e
    exact bad ⟨A,B,b,by unfold Blue at *; omega,.inl ⟨h,s⟩⟩
  intro A B b h k
  by_contra n
  unfold EndForces at n
  push Not at n
  refine bad ⟨A,B,b,k,.inr ⟨h,?_⟩⟩
  intro F
  obtain ⟨z,o,p,q⟩ := n F
  exact ⟨z,o,q,fun x m ↦ (p x m).1,fun x m ↦ (p x m).2⟩

/-- On all tested old points the red neighbourhood is known exactly.
The test can include additional witnesses chosen from the history. -/
def Tracks (M : code.Rep X) (A : X → Prop) (D : X → Prop)
    (extra : Finset X → Finset X) (F : Finset X) (z : X) :=
  D z ∧ z ∉ extra F ∧ ∀ t ∈ extra F, A t ↔ Red (M.L t z)

def ExtremeOver (M : code.Rep X) (b : ℕ) (extra : Finset X → Finset X)
    (F : Finset X) (z : X) :=
  ∀ t ∈ extra F, Red (M.L t z) ∨ M.L t z = b

theorem PageCover.From.track (h : From M A B) (extra : Finset X → Finset X) :
    Samples M A B (Tracks M A B extra) := by
  classical
  intro F
  obtain ⟨z,o,p,t⟩ := h (F ∪ extra F)
  exact ⟨z,fun m ↦ o (by simp [m]),p,fun x m ↦ t x (by simp [m]),
    p,fun m ↦ o (by simp [m]),fun x m ↦ t x (by simp [m])⟩

theorem PageCover.EndFrom.trackExtreme (h : EndFrom M A B b) (extra : Finset X → Finset X) :
    Samples M A B (fun F z ↦ Tracks M A B extra F z ∧ ExtremeOver M b extra F z) := by
  classical
  intro F
  obtain ⟨z,o,p,t,e⟩ := h (F ∪ extra F)
  exact ⟨z,fun m ↦ o (by simp [m]),p,fun x m ↦ t x (by simp [m]),
    ⟨p,fun m ↦ o (by simp [m]),fun x m ↦ t x (by simp [m])⟩,fun x m ↦ e x (by simp [m])⟩

/-- Fix A,B,b before choosing extra tests. If the first chain is
extreme it necessarily runs against the blue cross direction. -/
theorem ExtremeAsymmetry.realize (h : ExtremeAsymmetry M A B b)
    (extra : Finset X → Finset X) (keep : ∀ F, F ⊆ extra F) :
    ∃ (x y : ℕ → X) (a l c d : ℕ) (F G : ℕ → Finset X),
      OrderedHalfGraph M x y a l c d ∧
      (∀ i j, i < j → (x i ∈ F j ∧ y i ∈ F j) ∧ x i ∈ G j ∧ y i ∈ G j) ∧
      (∀ i, Tracks M A B extra (F i) (x i) ∧ Tracks M B (fun z ↦ ¬ A z) extra (G i) (y i)) ∧
      ((c = b ∧ l = 7 - b ∧ ∀ i, ExtremeOver M b extra (F i) (x i)) ∨
       (d = b ∧ ∀ i, ExtremeOver M b extra (G i) (y i))) := by
  rcases h with ⟨u,v⟩|⟨u,v⟩
  · obtain ⟨x,y,a,l,c,d,F,G,o,t,m⟩ := (u.trackExtreme extra).asymmetric (v.track extra)
    refine ⟨x,y,a,l,c,d,F,G,o,m,fun i ↦ ⟨(t i).1.1,(t i).2⟩,
      .inl ⟨?_,?_,fun i ↦ (t i).1.2⟩⟩
    · have e := (t 1).1.2 _ (keep _ (m 0 1 (by decide)).1.1)
      rw [(o.chains 0 1 (by decide)).1] at e
      have := o.first
      unfold Red at e
      omega
    have e := (t 1).1.2 _ (keep _ (m 0 1 (by decide)).1.2)
    rw [flip M o.blue (o.late 1 0 (by decide))] at e
    have := o.blue
    unfold Red at e
    omega
  obtain ⟨x,y,a,l,c,d,F,G,o,t,m⟩ := (u.track extra).asymmetric (v.trackExtreme extra)
  refine ⟨x,y,a,l,c,d,F,G,o,m,fun i ↦ ⟨(t i).1,(t i).2.1⟩,
    .inr ⟨?_,fun i ↦ (t i).2.2⟩⟩
  have e := (t 1).2.2 _ (keep _ (m 0 1 (by decide)).2.2)
  rw [(o.chains 0 1 (by decide)).2] at e
  have := o.second
  unfold Red at e
  omega

/-- After naming any countable list of old points, the i-th pair can
be tested on at least the first i of them. In a countable base this
gives convergence of both red neighbourhoods on every old point. -/
theorem ExtremeAsymmetry.sequence (h : ExtremeAsymmetry M A B b) (q : ℕ → X) :
    ∃ (x y : ℕ → X) (a l c d : ℕ), OrderedHalfGraph M x y a l c d ∧
      (∀ i, B (x i) ∧ ¬ A (y i)) ∧
      (∀ i j, j < i → (A (q j) ↔ Red (M.L (q j) (x i))) ∧
        (B (q j) ↔ Red (M.L (q j) (y i)))) ∧
      ((c = b ∧ l = 7 - b ∧ ∀ i j, j < i → ¬ A (q j) → M.L (q j) (x i) = b) ∨
       (d = b ∧ ∀ i j, j < i → ¬ B (q j) → M.L (q j) (y i) = b)) := by
  classical
  let extra (F : Finset X) := F ∪ (Finset.range F.card).image q
  obtain ⟨x,y,a,l,c,d,F,G,o,m,t,e⟩ := h.realize extra (fun _ ↦ Finset.subset_union_left)
  have inj : Function.Injective x := by
    have ne : ∀ i j, i < j → x i ≠ x j := by
      intro i j ij r
      have u := (o.chains i j ij).1
      rw [r,M.L_self] at u
      have := o.first
      omega
    intro i j eq
    exact le_antisymm (le_of_not_gt fun v ↦ ne j i v eq.symm)
      (le_of_not_gt fun v ↦ ne i j v eq)
  have mem {i j : ℕ} (lt : j < i) (H : Finset X) (old : ∀ n < i, x n ∈ H) :
      q j ∈ extra H := by
    have sub : (Finset.range i).image x ⊆ H := by
      intro z w
      obtain ⟨n,nm,rfl⟩ := Finset.mem_image.mp w
      exact old n (Finset.mem_range.mp nm)
    have r := Finset.card_le_card sub
    rw [Finset.card_image_of_injective _ inj,Finset.card_range] at r
    exact Finset.mem_union_right _ (Finset.mem_image_of_mem _
      (Finset.mem_range.mpr (lt.trans_le r)))
  have f (i j) (lt : j < i) := mem lt (F i) (fun n u ↦ (m n i u).1.1)
  have g (i j) (lt : j < i) := mem lt (G i) (fun n u ↦ (m n i u).2.1)
  refine ⟨x,y,a,l,c,d,o,fun i ↦ ⟨(t i).1.1,(t i).2.1⟩,
    fun i j lt ↦ ⟨(t i).1.2.2 _ (f i j lt),(t i).2.2.2 _ (g i j lt)⟩,?_⟩
  rcases e with ⟨r,s,v⟩|⟨r,v⟩
  · exact .inl ⟨r,s,fun i j lt n ↦ (v i _ (f i j lt)).resolve_left
      (mt ((t i).1.2.2 _ (f i j lt)).mpr n)⟩
  exact .inr ⟨r,fun i j lt n ↦ (v i _ (g i j lt)).resolve_left
    (mt ((t i).2.2.2 _ (g i j lt)).mpr n)⟩

end RACatalog.S0N2.RA79
