/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
import Mathlib.Data.Finset.Order
public import Solution.Theory.RA79.LimitClosure

/-! # Every nonempty family of red supports contains an isolated member -/

@[expose] public section
namespace RACatalog.S0N2.RA79.PageCover
open Filter
variable {X ι : Type*} {M : code.Rep X} {P : ι → X → Prop}
  (free : ∀ x y a b, ¬ HalfGraph M x y a b)

/-- Take a cluster point along an arbitrary ultrafilter. -/
theorem cluster (P : ι → X → Prop) (f : Ultrafilter ι) :
    ∃ A, Approximates P A ∧ ∀ F : Finset X,
      ∀ᶠ i in (f : Filter ι), ∀ t ∈ F, A t ↔ P i t := by
  classical
  let A (t) := ∀ᶠ i in (f : Filter ι), P i t
  have all (F : Finset X) : ∀ᶠ i in (f : Filter ι), ∀ t ∈ F, A t ↔ P i t := by
    apply (eventually_all_finset F).mpr
    intro t _
    by_cases h : A t
    · exact (show ∀ᶠ i in (f : Filter ι), P i t from h).mono fun i p ↦ iff_of_true h p
    have n : ∀ᶠ i in (f : Filter ι), ¬ P i t :=
      Ultrafilter.frequently_iff_eventually.mp (not_eventually.mp h)
    exact n.mono fun _ p ↦ iff_of_false h p
  exact ⟨A,fun F ↦ (all F).exists,all⟩

private theorem representatives (P : ι → X → Prop) (S : Finset ι) :
    ∃ G : Finset X, ∀ x, ∃ y ∈ G, ∀ i ∈ S, P i x ↔ P i y := by
  classical
  let f (x : X) := S.filter (fun i ↦ P i x)
  have fin : (Set.range f).Finite :=
    S.powerset.finite_toSet.subset (by
      rintro _ ⟨x,rfl⟩
      exact Finset.mem_powerset.mpr (Finset.filter_subset _ _))
  let := fin.fintype
  choose z eq using (fun u : Set.range f ↦ u.property)
  refine ⟨Finset.univ.image z,fun x ↦ ?_⟩
  let u : Set.range f := ⟨f x,x,rfl⟩
  refine ⟨z u,Finset.mem_image_of_mem _ (Finset.mem_univ u),fun i m ↦ ?_⟩
  have h : f (z u) = f x := eq u
  simpa [f,m] using (show i ∈ f x ↔ i ∈ f (z u) by rw [h])

/-- Preserve the old observations but distinguish two points indistinguishable
to every support chosen so far. -/
private theorem refineTest [DecidableEq ι]
    (split : ∀ i, ∀ F : Finset X, ∃ j, (∀ x ∈ F, P i x ↔ P j x) ∧ P i ≠ P j)
    (i : ι) (F : Finset X) (S : Finset ι) :
    ∃ j x y, (∀ t ∈ F, P i t ↔ P j t) ∧ P j x ∧ ¬ P j y ∧
      ∀ k ∈ insert i S, P k x ↔ P k y := by
  classical
  obtain ⟨G,g⟩ := representatives P (insert i S)
  obtain ⟨j,m,d⟩ := split i (F ∪ G)
  obtain ⟨x,n⟩ : ∃ x, ¬ (P i x ↔ P j x) := by
    by_contra! same
    exact d (funext fun x ↦ propext (same x))
  obtain ⟨y,o,r⟩ := g x
  have v := (r i (Finset.mem_insert_self _ _)).trans (m y (Finset.mem_union_right _ o))
  have t := fun a h ↦ m a (Finset.mem_union_left _ h)
  by_cases p : P j x
  · exact ⟨j,x,y,t,p,fun b ↦ n (iff_of_true (v.mpr b) p),r⟩
  exact ⟨j,y,x,t,v.mp (by tauto),p,fun k a ↦ (r k a).symm⟩

include free in
/-- No restriction on the cardinality of the base or the family is needed. -/
theorem isolatedLimit [Nonempty ι] (a : ∀ i, Limit M (P i)) :
    ∃ i, ∃ F : Finset X, ∀ j, (∀ x ∈ F, P i x ↔ P j x) → P i = P j := by
  classical
  by_contra! split
  choose j x y step using refineTest split
  obtain ⟨root⟩ := ‹Nonempty ι›
  let T := ι × Finset X × Finset ι
  let next : T → T := fun (i,F,S) ↦
    (j i F S,insert (x i F S) (insert (y i F S) F),insert i S)
  let s : ℕ → T := Nat.rec (root,∅,∅) (fun _ t ↦ next t)
  let k (n : ℕ) := (s n).1
  let F (n : ℕ) := (s n).2.1
  let S (n : ℕ) := (s n).2.2
  have inc : Monotone F := monotone_nat_of_le_succ fun n ↦
    Finset.subset_insert _ _ |>.trans (Finset.subset_insert _ _)
  have grows : Monotone S := monotone_nat_of_le_succ fun n ↦ Finset.subset_insert _ _
  have matchF (n m : ℕ) (h : n ≤ m) (t : X) (u : t ∈ F n) : P (k n) t ↔ P (k m) t := by
    induction m, h using Nat.le_induction with
    | base => rfl
    | succ m h ih => exact ih.trans ((step (k m) (F m) (S m)).1 t (inc h u))
  let f := Ultrafilter.of (atTop : Filter ℕ)
  obtain ⟨A,ap,ev⟩ := cluster (fun n ↦ P (k n)) f
  obtain ⟨J,test⟩ := ap.positiveTest free fun n ↦ a (k n)
  obtain ⟨n,b⟩ := Finset.exists_le J
  have agree (t) (u : t ∈ F (n+1)) : A t ↔ P (k (n+1)) t := by
    have late : ∀ᶠ m in (f : Filter ℕ), n+1 ≤ m :=
      (eventually_ge_atTop _).filter_mono (Ultrafilter.of_le _)
    obtain ⟨m,e,h⟩ := ((ev (F (n+1))).and late).exists
    exact (e t u).trans (matchF _ _ h t u).symm
  obtain ⟨_,p,q,w⟩ := step (k n) (F n) (S n)
  let u := x (k n) (F n) (S n)
  let v := y (k n) (F n) (S n)
  have hu : u ∈ F (n+1) := Finset.mem_insert_self _ _
  have hv : v ∈ F (n+1) := Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
  obtain ⟨m,o,r,t⟩ := test u v ((agree u hu).mpr p) (mt (agree v hv).mp q)
  have h : k m ∈ S (m+1) := Finset.mem_insert_self _ _
  exact t ((w (k m) (grows (Nat.succ_le_succ (b _ o)) h)).mp r)

end RACatalog.S0N2.RA79.PageCover
