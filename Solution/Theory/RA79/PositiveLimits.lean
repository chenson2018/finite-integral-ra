/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Solution.Theory.RA79.CentreTests
public import Solution.Theory.RA79.PageCount

/-! # Recognizing red limits by finitely many positive red tests -/

@[expose] public section
namespace RACatalog.S0N2.RA79.PageCover
open Filter Deletion
variable {X : Type*} {M : code.Rep X} {A B : X → Prop}

private theorem blueRow {x : ℕ → X} {b : Fin 5} (ne : x 0 ≠ x 2)
    (h : ∀ i j, i < j → M.L (x i) (x j) = b.val) : BlueChain M x := by
  have nr : ¬ Red b.val := fun r ↦ comparable M r (h 0 1 (by decide)) (h 0 2 (by decide))
    (by rw [h 1 2 (by decide)]; exact r)
  have nz : b.val ≠ 0 := fun e ↦ ne ((M.eq_zero_iff _ _).mp ((h 0 2 (by decide)).trans e))
  exact ⟨_,by unfold Red at nr; omega,h⟩

/-- The approximating family can be restricted arbitrarily in advance.
One finite list then distinguishes every positive example from every
negative example by a red contact in the specified direction. -/
theorem From.positiveTest (a : From M A B) (free : ∀ x y c d, ¬ HalfGraph M x y c d) :
    ∃ F : Finset X, (∀ t ∈ F, B t) ∧ ∀ x y, A x → ¬ A y →
      ∃ t ∈ F, Red (M.L x t) ∧ ¬ Red (M.L y t) := by
  classical
  by_contra! bad
  let good (p : Fin 3 → X) := A (p 0) ∧ ¬ A (p 1) ∧ B (p 2)
  let rel (p q : Fin 3 → X) := (∀ u, p u ≠ q 2) ∧ Red (M.L (p 0) (q 2)) ∧
    ¬ Red (M.L (p 1) (q 2)) ∧ (Red (M.L (q 0) (p 2)) → Red (M.L (q 1) (p 2)))
  have more (S : Finset (Fin 3 → X)) (g : ∀ p ∈ S, good p) :
      ∃ q, good q ∧ ∀ p ∈ S, rel p q := by
    let F := S.biUnion fun p ↦ Finset.univ.image p
    obtain ⟨x,y,u,v,h⟩ := bad (S.image (fun p ↦ p 2)) (by
      intro t m
      obtain ⟨p,r,rfl⟩ := Finset.mem_image.mp m
      exact (g p r).2.2)
    obtain ⟨z,o,b,e⟩ := a F
    let q (i : Fin 3) := if i = 0 then x else if i = 1 then y else z
    refine ⟨q,⟨u,v,b⟩,fun p m ↦ ?_⟩
    have mem (i) : p i ∈ F := Finset.mem_biUnion.mpr
      ⟨p,m,Finset.mem_image_of_mem p (Finset.mem_univ i)⟩
    exact ⟨fun i t ↦ o ((show p i = z from t) ▸ mem i),
      (e _ (mem 0)).mp (g p m).1,mt (e _ (mem 1)).mpr (g p m).2.1,
      h _ (Finset.mem_image_of_mem _ m)⟩
  obtain ⟨p,_,s⟩ := exists_seq_of_forall_finset_exists good rel more
  let c (i j : ℕ) (u v : Fin 3) : Fin 5 := ⟨M.L (p i u) (p j v),M.lt _ _⟩
  obtain ⟨k,d,inc,hom⟩ := thin c
  let q (u : Fin 3) (i : ℕ) := p (k i) u
  have eq (u v) (i j : ℕ) (lt : i < j) : M.L (q u i) (q v j) = (d u v).val :=
    congrArg (fun f ↦ (f u v).val) (hom i j lt)
  have r (i j : ℕ) (lt : i < j) := s _ _ (inc lt)
  have col := blueRow (x := q 2) ((r 0 2 (by decide)).1 2) (eq 2 2)
  have sym (u : Fin 3) : Red (M.L (q u 0) (q 2 1)) ↔ Red (M.L (q u 1) (q 2 0)) := by
    have right : Red (M.L (q u 1) (q 2 0)) ↔ Red (d 2 u).val := by
      rw [← eq 2 u 0 1 (by decide)]
      exact ⟨reverseRed M,reverseRed M⟩
    rw [eq _ _ 0 1 (by decide),right]
    have a₁ : 0 < (d u 2).val := Nat.pos_of_ne_zero fun e ↦
      (r 0 1 (by decide)).1 u ((M.eq_zero_iff _ _).mp ((eq u 2 0 1 (by decide)).trans e))
    have a₂ : 0 < (d 2 u).val := by
      apply Nat.pos_of_ne_zero
      intro e
      have b := (M.eq_zero_iff _ _).mp ((eq 2 u 0 2 (by decide)).trans e)
      have f := (M.eq_zero_iff _ _).mp ((eq 2 u 1 2 (by decide)).trans e)
      exact (r 0 1 (by decide)).1 2 (b.trans f.symm)
    by_cases same : q u 0 = q u 2
    · rw [← eq u 2 0 1 (by decide),← eq 2 u 1 2 (by decide),same]
      exact ⟨reverseRed M,reverseRed M⟩
    exact halfGraphSymmetry free (blueRow same (eq u u)) col a₁ a₂ (eq u 2) (eq 2 u)
  obtain ⟨_,yes,no,h⟩ := r 0 1 (by decide)
  exact no ((sym 1).mpr (h ((sym 0).mp yes)))

/-- A monotone Boolean combination of finitely many red neighbourhoods. -/
theorem From.formula (a : From M A B) (free : ∀ x y c d, ¬ HalfGraph M x y c d) :
    ∃ F : Finset X, (∀ t ∈ F, B t) ∧ ∀ y, A y ↔
      ∃ x, A x ∧ ∀ t ∈ F, Red (M.L x t) → Red (M.L y t) := by
  obtain ⟨F,b,p⟩ := a.positiveTest free
  refine ⟨F,b,fun y ↦ ⟨fun h ↦ ⟨y,h,fun _ _ r ↦ r⟩,?_⟩⟩
  rintro ⟨x,u,e⟩
  by_contra n
  obtain ⟨t,m,r,z⟩ := p x y u n
  exact z (e t m r)

/-- The positive formula can use only points completing a prescribed
red edge of A. Any additional finite test can be imposed on them too. -/
theorem From.pageTest {i j : X} (a : From M A B) (free : ∀ x y c d, ¬ HalfGraph M x y c d)
    (ai : A i) (aj : A j) (ij : M.L i j = 1) (E : Finset X) :
    ∃ F : Finset X, (∀ t ∈ F, B t ∧ t ∉ E ∧ OnPage M 1 i j t ∧
      ∀ u ∈ E, A u ↔ Red (M.L u t)) ∧ ∀ x y, A x → ¬ A y →
        ∃ t ∈ F, Red (M.L x t) ∧ ¬ Red (M.L y t) := by
  classical
  apply From.positiveTest _ free
  intro D
  obtain ⟨z,o,b,g⟩ := a (insert i (insert j (D ∪ E)))
  exact ⟨z,fun m ↦ o (by simp [m]),⟨b,fun m ↦ o (by simp [m]),
    redTriangle M ij ((g i (by simp)).mp ai) ((g j (by simp)).mp aj),
    fun u m ↦ g u (by simp [m])⟩,fun u m ↦ g u (by simp [m])⟩

/-- A support is a finite union of finite intersections of ordinary
red neighbourhoods. No negation is needed in this description. -/
theorem Limit.dnf (a : Limit M A) (free : ∀ x y c d, ¬ HalfGraph M x y c d) :
    ∃ U : Finset (Finset X), ∀ y, A y ↔ ∃ S ∈ U, ∀ t ∈ S, Red (M.L y t) := by
  classical
  have fromAll : From M A (fun _ ↦ True) := by
    intro F
    obtain ⟨z,o,e⟩ := a F
    exact ⟨z,o,trivial,e⟩
  obtain ⟨F,_,test⟩ := fromAll.formula free
  let P (x : X) := F.filter (fun t ↦ Red (M.L x t))
  refine ⟨F.powerset.filter (fun S ↦ ∃ x, A x ∧ P x = S),fun y ↦ ?_⟩
  rw [test y]
  constructor
  · rintro ⟨x,h,e⟩
    exact ⟨P x,Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.filter_subset _ _),
      x,h,rfl⟩,fun t m ↦ (Finset.mem_filter.mp m).elim (e t)⟩
  rintro ⟨S,m,e⟩
  obtain ⟨x,h,rfl⟩ := (Finset.mem_filter.mp m).2
  exact ⟨x,h,fun t f r ↦ e t (Finset.mem_filter.mpr ⟨f,r⟩)⟩

theorem countableLimits (M : code.Rep X) [Countable X] (free : ∀ x y a b, ¬ HalfGraph M x y a b) :
    Set.Countable {A | Limit M A} := by
  let f (U : Finset (Finset X)) (y : X) := ∃ S ∈ U, ∀ t ∈ S, Red (M.L y t)
  apply (Set.countable_range f).mono
  intro A h
  obtain ⟨U,a⟩ := Limit.dnf (M := M) (A := A) h free
  exact ⟨U,funext fun x ↦ propext (a x).symm⟩

end RACatalog.S0N2.RA79.PageCover
