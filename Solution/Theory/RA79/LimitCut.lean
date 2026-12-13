/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Solution.Theory.RA79.CutSigns
public import Solution.Theory.RA79.PageFinite

/-!
# Approaching an independent limit from a fixed side

Every independent limit of red neighbourhoods has a full column
realized on arbitrarily large samples from one side. When six colours
are necessary, both blue sides occur, so the separator theorem
applies to the original limit itself.
-/

@[expose] public section
namespace RACatalog.S0N2.RA79.PageCover
open Deletion IndependentCut

variable {X : Type*} {M : code.Rep X} {W : X → Prop}

theorem Limit.column (lim : Limit M W) (ind : Independent M W) [Nonempty X] :
    ∃ f : X → ℕ, (∀ x, W x ↔ Red (f x)) ∧
      (∀ x, f x = 3 ∨ f x = 4 ∨ Red (f x)) ∧
      (∀ x y, f x = 4 → f y = 3 → M.L x y ≠ 3) ∧
      ∃ b, Blue b ∧ ∀ G : Finset X, ∃ z ∉ G, f z = b ∧ ∀ x ∈ G, M.L x z = f x := by
  classical
  choose z out matchW using lim
  have sparse (D) : NoPage M D (z D) :=
    fun i j a c ↦ ind _ _ ((matchW D i a.1).mpr a.2) ((matchW D j c.1).mpr c.2)
  obtain ⟨f,cov,cut,_,sample⟩ := independentLimit M (.inl rfl) ∅ z (by simpa using out)
    (by simpa using sparse)
  simp only [Finset.empty_union] at sample
  have eq (x) : W x ↔ Red (f x) := by
    obtain ⟨D,sub,e⟩ := sample {x}
    rw [← e x (by simp)]
    exact matchW D _ (sub (by simp))
  obtain ⟨E,_,dom⟩ := dominatingAway M ∅
  obtain ⟨t,m,r⟩ := dom (z E)
  have wt := (matchW E t m).mpr (reverseRed M r)
  refine ⟨f,eq,cov,cut,?_⟩
  by_contra! no
  obtain ⟨A,a⟩ := no 3 (.inl rfl)
  obtain ⟨B,c⟩ := no 4 (.inr rfl)
  obtain ⟨D,sub,e⟩ := sample (insert t (A ∪ B))
  have av : A ⊆ D := fun _ i ↦ sub (by simp [i])
  have bv : B ⊆ D := fun _ i ↦ sub (by simp [i])
  rcases cov (z D) with g|g|g
  · obtain ⟨i,h,n⟩ := a _ (fun u ↦ out D (av u)) g
    exact n (e _ (by simp [h]))
  · obtain ⟨i,h,n⟩ := c _ (fun u ↦ out D (bv u)) g
    exact n (e _ (by simp [h]))
  exact ind t _ wt ((eq _).mpr g) ((matchW _ t (sub (by simp))).mp wt)

theorem Limit.partition [Nonempty X] (lim : Limit M W) (ind : Independent M W)
    (six : ExactPalette M 6) :
    ∃ f : X → ℕ, (∀ x, W x ↔ Red (f x)) ∧
      (∀ x, f x = 3 ∨ f x = 4 ∨ W x) ∧
      (∀ x y, f x = 4 → f y = 3 → M.L x y ≠ 3) ∧
      (∀ q, f q = 3 → ¬ W q) ∧ (∀ q, f q = 4 → ¬ W q) ∧
      ∃ x u y, f x = 3 ∧ f u = 4 ∧ W y := by
  classical
  obtain ⟨f,eq,cov,cut,_,_,sample⟩ := lim.column ind
  obtain ⟨E,force⟩ := twoExits M six ∅
  obtain ⟨z,out,_,agree⟩ := sample E
  have hit (q) (e : q ∈ E) : W q ↔ Red (M.L q z) := by rw [agree _ e,eq]
  obtain ⟨⟨x,i,_,a,⟨y,j,r,_⟩,_⟩,⟨u,m,_,c,_⟩⟩ := force z out
    (fun s t p q ↦ ind _ _ ((hit _ p.1).mpr p.2) ((hit _ q.1).mpr q.2))
  have g := (agree x i).symm.trans a
  have h := (agree u m).symm.trans c
  have wy := (hit _ j).mpr r
  have low (q) (e : f q = 3) (w : W q) := rb ((eq q).mp w) (.inl rfl) e
  have high (q) (e : f q = 4) (w : W q) := rb ((eq q).mp w) (.inr rfl) e
  have all (q) : f q = 3 ∨ f q = 4 ∨ W q := by rw [eq]; exact cov q
  exact ⟨f,eq,all,cut,low,high,x,u,y,g,h,wy⟩

theorem Limit.ends {b : ℕ} [Nonempty X] (lim : Limit M W) (ind : Independent M W)
    (six : ExactPalette M 6) (k : Blue b) (F : Finset X) :
    ∃ v, W v ∧ ∀ w, W w → M.L v w = b → Extreme M F b w := by
  obtain ⟨f,_,all,cut,low,high,x,u,y,g,h,wy⟩ := lim.partition ind six
  rcases k with rfl|rfl
  · exact eventuallyExtreme (.inl rfl) ind all cut high wy h low g F
  have swap (q) : f q = 4 ∨ f q = 3 ∨ W q := by simpa only [or_left_comm] using all q
  have rc (s t) (l : f s = 3) (p : f t = 4) (e : M.L s t = 4) :=
    cut _ _ p l (flip M (.inr rfl) e)
  exact eventuallyExtreme (.inr rfl) ind swap rc low wy g high h F

end RACatalog.S0N2.RA79.PageCover
