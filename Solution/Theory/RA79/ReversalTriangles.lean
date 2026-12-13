/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Solution.Theory.RA79.LowReversals

/-! # Triangle completion at an exceptional sign forces an interior limit -/

@[expose] public section
namespace RACatalog.S0N2.RA79.PageCover.Vertex
open Deletion Filter
variable {X : Type*} {M : code.Rep X} {A Q D : Vertex M} {d : ℕ} {P R : X → ℕ} {a : X}
  (free : ∀ x y c e, ¬ HalfGraph M x y c e) (fin : StraightEnds M)

/-- A triangle x,a,t of sign d, with x realizing the signed low profile P
and t realizing D. The exceptional red edge t,x joins two limits which
do not see each other. -/
def Completions (A Q D : Vertex M) (P : X → ℕ) (a : X) (d : ℕ) :=
  ∀ F : Finset X, ∃ x ∉ F, ∃ t ∉ F, A.val x ∧ ¬ A.val t ∧ ¬ Q.val t ∧
    M.L x a = d ∧ M.L a t = d ∧ M.L t x = d ∧
    ∀ u ∈ F, (∀ e, Red e → (P u = e ↔ M.L x u = e)) ∧
      (Red (M.L u x) ∨ M.L u x = 4) ∧ (D.val u ↔ Red (M.L u t))

theorem Reversals.complete (p : Reversals A Q d R) (s : Over Q P)
    (h : P a = d) (k : R a = 3 - d) :
    ∃ D, Completions A Q D P a d := by
  classical
  have r := p.lock.red
  have qa := (s.2 a).mpr (h.symm ▸ r)
  have ne : P a ≠ R a := by unfold Red at r; omega
  obtain ⟨G,g⟩ := p.lock.force Q p.low p.adjacent
  choose x o v using fun F : Finset X ↦ s.1 (insert a (G ∪ F))
  have xa (F) := (v F a (by simp)).1 d r |>.mp h
  choose t u w using fun F ↦ Deletion.complete r (xa F)
  have out (F) : ¬ Q.val (t F) := fun m ↦
    s.isolated p.base qa ne _ m ((u F).symm ▸ r)
  have fresh (F) : t F ∉ F := fun m ↦ out F ((s.2 _).mpr
    ((matchRed (v F _ (by simp [m])).1).mpr ((w F).symm ▸ r)))
  have inside (F) : A.val (x F) ∧ ¬ A.val (t F) := by
    obtain ⟨b,y,c,e⟩ := g (x F) (fun m ↦ o F (by simp [m]))
      (fun y m ↦ (s.2 _).trans (matchRed (v F y (by simp [m])).1))
    refine ⟨b,fun n ↦ ?_⟩
    obtain ⟨j,l,f⟩ := A.property.allFrom.block (x F) b
    have := f y c
    have := f _ n
    have := rev r (w F)
    unfold Red at r l
    omega
  let U := Ultrafilter.of (atTop : Filter (Finset X))
  obtain ⟨B,_,test⟩ := cluster (fun F y ↦ Red (M.L y (t F))) U
  have pick (F : Finset X) : ∃ H, F ⊆ H ∧ ∀ y ∈ F, B y ↔ Red (M.L y (t H)) := by
    have large : ∀ᶠ H in (U : Filter _), F ⊆ H :=
      (eventually_ge_atTop F).filter_mono (Ultrafilter.of_le _)
    exact (large.and (test F)).exists
  have b : Limit M B := by
    intro F
    obtain ⟨H,z,l⟩ := pick F
    exact ⟨t H,fun m ↦ fresh H (z m),l⟩
  refine ⟨⟨B,b⟩,fun F ↦ ?_⟩
  obtain ⟨H,z,l⟩ := pick F
  refine ⟨x H,fun m ↦ o H (by simp [z m]),t H,fun m ↦ fresh H (z m),
    (inside H).1,(inside H).2,out H,xa H,u H,w H,fun y m ↦ ?_⟩
  have e := v H y (by simp [z m])
  exact ⟨e.1,e.2.1,l y m⟩

include free in
theorem Completions.misses (c : Completions A Q D P a d) : ¬ D.Adj A ∧ ¬ D.Adj Q := by
  classical
  obtain ⟨F,f⟩ := observe free (Set.toFinite ({A,Q} : Set (Vertex M))) D
  obtain ⟨_,_,t,o,_,u,v,_,_,_,k⟩ := c F
  have h := f t o (fun y m ↦ (k y m).2.2)
  exact ⟨mt (h A (by simp)).mpr u,mt (h Q (by simp)).mpr v⟩

theorem Completions.hit (c : Completions A Q D P a d) (r : Red d) : D.val a := by
  classical
  obtain ⟨_,_,_,_,_,_,_,_,h,_,k⟩ := c {a}
  exact (k a (by simp)).2.2.mpr (h.symm ▸ r)

theorem Completions.exclude (c : Completions A Q D P a d) (r : Red d)
    {y : X} (e : P y = 3 - d) : ¬ D.val y := by
  classical
  obtain ⟨x,_,t,_,_,_,_,_,_,h,k⟩ := c {y}
  have l := k y (by simp)
  exact mt l.2.2.mp (comparable M (rr r) ((l.1 _ (rr r)).mp e) (rev r h))

include free fin in
/-- All the exceptional signs force different limits, simultaneously
avoiding any prescribed finite set of limits, including both ends. -/
theorem Reversals.interior (p : Reversals A Q d R) {S : Set (Vertex M)} (s : S.Finite) :
    ∃ (a : ℕ → X) (P : ℕ → X → ℕ) (D : ℕ → Vertex M), BlueChain M a ∧
      (∀ i, Over Q (P i) ∧ P i (a i) = d ∧ R (a i) = 3 - d ∧
        Completions A Q (D i) (P i) (a i) d ∧ ¬ (D i).Adj A ∧ ¬ (D i).Adj Q ∧
        D i ∉ S ∧ ¬ (D i).EndAt 3 ∧ ¬ (D i).EndAt 4) ∧
      (∀ i j, i ≠ j → P i (a j) = 3 - d) ∧ ∀ i j, (D i).val (a j) ↔ i = j := by
  classical
  have small := (s.union (fin.finite 3 (.inl rfl))).union (fin.finite 4 (.inr rfl))
  obtain ⟨F,t⟩ := observe free small A
  obtain ⟨a,P,chain,h,e⟩ := p.array free fin F
  choose D c using fun i ↦ p.complete (h i).1 (h i).2.1 (h i).2.2.1
  refine ⟨a,P,D,chain,fun i ↦ ?_,e,fun i j ↦ ?_⟩
  · obtain ⟨u,v,w,o,g⟩ := h i
    have m := (c i).misses free
    have n : D i ∉ S ∪ {J | J.EndAt 3} ∪ {J | J.EndAt 4} := fun z ↦
      m.1 (((t _ o (fun y l ↦ (g y l).1) (D i) z).mp ((c i).hit p.lock.red)).symm free)
    exact ⟨u,v,w,c i,m.1,m.2,fun r ↦ n (.inl (.inl r)),fun r ↦ n (.inl (.inr r)),
      fun r ↦ n (.inr r)⟩
  exact ⟨fun m ↦ by_contra fun n ↦ (c i).exclude p.lock.red (e i j n) m,
    fun g ↦ g ▸ (c i).hit p.lock.red⟩

end RACatalog.S0N2.RA79.PageCover.Vertex
