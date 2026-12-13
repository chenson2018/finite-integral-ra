/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Solution.Theory.RA79.CutTriangles

/-!
# Even directed cycles on each side of a cut in 79₈₃

Failure of cofinality propagates two steps along a path of the
corresponding red sign. This gives alternating classes on a directed
cycle, even when the cycle has several exceptional points.
-/
@[expose] public section

namespace RACatalog.S0N2.RA79.Deletion.Split

variable {X : Type*} {M : code.Rep X} {b d : ℕ} {x y z : X} {S : Split M b}

/-- A neighbour reached with sign d from an exceptional point cannot
have any neighbour with cofinal role d. -/
theorem propagate (u : S.D x) (v : S.D y) (w : S.D z) (r : Red d)
    (e : M.L x y = d) (g : Red (M.L y z)) (n : ¬ S.CofinalRole x d) :
    ¬ S.CofinalRole z d := by
  classical
  intro a
  have c : S.CofinalRole y d := by
    by_contra k
    exact S.independentNotCofinal r x y ⟨u,n⟩ ⟨v,k⟩ (e.symm ▸ r)
  unfold CofinalRole at n
  push Not at n
  obtain ⟨F,bad⟩ := n
  obtain ⟨G,sub,test⟩ := S.cofinalTest r (insert x (insert y F))
  obtain ⟨h,p,zh,m⟩ := a G
  have xh := (m x (sub (by simp))).resolve_right fun f ↦ by
    obtain ⟨t,i,l,k⟩ := bad h p f
    exact k ((m t (sub (by simp [i]))).resolve_left l)
  rcases test h p m y (by simp) v c with yh|yh
  · have q := (cyc r e xh (show Red (M.L y h) from yh.symm ▸ rr r)).2
    unfold Red at r
    omega
  exact belowIndependent p.1 y z ⟨v,yh⟩ ⟨w,zh⟩ g

/-- Every periodic directed red walk in one piece has even period. -/
theorem evenPeriod (S : Split M b) (r : Red d) (f : ℕ → X) (n : ℕ)
    (side : ∀ i, S.D (f i)) (edge : ∀ i, M.L (f i) (f (i + 1)) = d)
    (period : ∀ i, f (i + n) = f i) : n % 2 = 0 := by
  classical
  have alt (P : ℕ → Prop) (start : P 0) (last : P n)
      (step : ∀ i < n, P (i+1) ↔ ¬ P i) : n % 2 = 0 := by
    have rule (i : ℕ) (a : i ≤ n) : P i ↔ i % 2 = 0 := by
      induction i with
      | zero => simp [start]
      | succ i ih =>
        rw [step i a,ih (by omega)]
        omega
    exact (rule n le_rfl).mp last
  by_cases ex : ∃ k, ¬ S.CofinalRole (f k) d
  · obtain ⟨k,a⟩ := ex
    let P (i : ℕ) := ¬ S.CofinalRole (f (k+i)) d
    have two (i : ℕ) (p : P i) : P (i+2) :=
      propagate (side _) (side _) (side _) r (edge (k+i))
        (show Red (M.L (f (k+i+1)) (f (k+i+2))) from (edge (k+i+1)).symm ▸ r) p
    have cover (i : ℕ) : P i ∨ P (i+1) := by
      induction i with
      | zero => exact .inl a
      | succ i ih => exact ih.elim (fun p ↦ .inr (two i p)) Or.inl
    refine alt P a (by unfold P; rwa [period]) fun i _ ↦ ⟨?_,(cover i).resolve_left⟩
    exact fun q p ↦ S.independentNotCofinal r _ _ ⟨side (k+i),p⟩ ⟨side (k+i+1),q⟩
      ((edge (k+i)).symm ▸ r)
  let F := (Finset.range (n+1)).image f
  obtain ⟨h,p,m⟩ := S.twoClasses r F fun x i _ a ↦ by
    obtain ⟨k,_,rfl⟩ := Finset.mem_image.mp i
    exact (ex ⟨k,a⟩).elim
  have cases' (i) (a : i ≤ n) := m _ (Finset.mem_image_of_mem f
    (Finset.mem_range.mpr (show i < n+1 by omega))) (side i)
  let P (i : ℕ) := M.L (f i) h = M.L (f 0) h
  refine alt P rfl (by unfold P; rw [show f n = f 0 by simpa using period 0]) fun i a ↦ ?_
  have diff : M.L (f i) h ≠ M.L (f (i+1)) h := by
    intro e
    have k : Red (M.L (f i) (f (i+1))) := (edge i).symm ▸ r
    rcases cases' i a.le with t|t
    · exact sameRed M (t.symm ▸ rr r) e k
    exact belowIndependent p.1 _ _ ⟨side i,t⟩ ⟨side (i+1),e.symm.trans t⟩ k
  have := cases' i a.le
  have := cases' (i+1) a
  have := cases' 0 (Nat.zero_le _)
  unfold P
  omega

end RACatalog.S0N2.RA79.Deletion.Split

namespace RACatalog.S0N2.RA79
open Deletion

variable {X : Type*} {M : code.Rep X} {A : X → Prop} {d n : ℕ}

/-- If a directed red walk of odd period survives deletion, all
remaining points are mutually reachable. -/
theorem outsideOddPeriod (a : Block M A) (r : Red d) (f : ℕ → X)
    (out : ∀ i, ¬ A (f i)) (edge : ∀ i, M.L (f i) (f (i + 1)) = d)
    (period : ∀ i, f (i + n) = f i) (odd : n % 2 = 1)
    {x y} (u : ¬ A x) (v : ¬ A y) : OutsidePath M A 3 x y := by
  by_contra fail
  obtain ⟨S,rfl,_⟩ := splitOfFailure a u v fail
  have run {b} (T : Split M b) (e : T.A = S.A) (p : T.D (f 0)) : False := by
    have side (i) : T.D (f i) := by
      induction i with
      | zero => exact p
      | succ i ih =>
        exact Split.stays ih ((edge i).symm ▸ r) (by rw [e]; exact out _)
    have := T.evenPeriod r f n side edge period
    omega
  exact ((S.cover _).resolve_left (out 0)).elim (run S.swap rfl) (run S rfl)

end RACatalog.S0N2.RA79
