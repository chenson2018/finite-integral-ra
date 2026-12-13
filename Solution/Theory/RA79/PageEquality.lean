/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Solution.Theory.RA79.PageCount

/-! # Endpoint restrictions for covers by six pages -/

@[expose] public section
namespace RACatalog.S0N2.RA79.PageCover.Family
open Deletion

variable {X ι : Type*} {M : code.Rep X} {d : ℕ} {u v : ι → X} {F : Finset ι}
  {i j k l : ι} {x y : X} (a : Family M d F u v) (size : F.card = 6)
include a size

/-- The incoming tail and head indices at a point are disjoint and
together number at most three. -/
theorem incomingBound (x : X) (T H : Finset ι) (ts : T ⊆ F) (hs : H ⊆ F)
    (t : ∀ i ∈ T, M.L (u i) x = d) (h : ∀ i ∈ H, M.L (v i) x = d) :
    T.card + H.card ≤ 3 := by
  classical
  have dis : Disjoint T H := Finset.disjoint_left.mpr fun i m n ↦
    sameRed M ((t i m).symm ▸ a.red) ((t i m).trans (h i n).symm)
      ((a.edge i (ts m)).symm ▸ a.red)
  have b := a.bound x (T ∪ H) (Finset.union_subset ts hs) (by
    intro i m
    rcases Finset.mem_union.mp m with e|e
    · exact .inl ((t i e).symm ▸ a.red)
    exact .inr (h i e))
  rw [Finset.card_union_of_disjoint dis] at b
  omega

theorem incomingTails (x : X) (T : Finset ι) (sub : T ⊆ F)
    (t : ∀ i ∈ T, M.L (u i) x = d) : T.card ≤ 2 := by
  obtain ⟨k,m,p⟩ := a.cover x
  have b := a.incomingBound size x T {k} sub (by simp [m]) t (by simpa using p.1)
  rw [Finset.card_singleton] at b
  omega

theorem tailsInj : Set.InjOn u ↑F := by
  classical
  intro i hi j hj eq
  change i ∈ F at hi
  change j ∈ F at hj
  by_contra ne
  obtain ⟨E,sub,n,ok⟩ := a.free (u i)
  obtain ⟨k,m,e,f⟩ : ∃ k ∈ E, k ≠ i ∧ k ≠ j := by
    by_contra! bad
    have small : E ⊆ {i,j} := by
      intro k m
      by_cases e : k = i
      · simp [e]
      simp [bad k m e]
    have b := Finset.card_le_card small
    simp [n,ne] at b
  obtain ⟨x,p,q⟩ := commonTarget a.red (ok k m).1
  have b := a.incomingTails size x {k,i,j} (by simp [Finset.insert_subset_iff,sub m,hi,hj])
    (by simp [p,q,← eq])
  simp [e,f,ne] at b

theorem headsInj : Set.InjOn v ↑F := a.reverse.tailsInj size

/-- Only one head index can point to a common target of two tails. -/
theorem uniqueHead (hi : i ∈ F) (hj : j ∈ F) (ne : i ≠ j)
    (p : M.L (u i) x = d) (q : M.L (u j) x = d)
    (hk : k ∈ F) (hl : l ∈ F) (r : M.L (v k) x = d) (s : M.L (v l) x = d) :
    k = l := by
  classical
  by_contra diff
  have b := a.incomingBound size x {i,j} {k,l}
    (by simp [Finset.insert_subset_iff,hi,hj]) (by simp [Finset.insert_subset_iff,hk,hl])
    (by simp [p,q]) (by simp [r,s])
  simp [ne,diff] at b

theorem uniquePage (hi : i ∈ F) (hj : j ∈ F) (ne : i ≠ j)
    (p : M.L (u i) x = d) (q : M.L (u j) x = d) :
    ∃! k, k ∈ F ∧ OnPage M d (u k) (v k) x := by
  obtain ⟨k,m,t⟩ := a.cover x
  exact ⟨k,⟨m,t⟩,fun _ h ↦ a.uniqueHead size hi hj ne p q h.1 m h.2.1 t.1⟩

theorem overlapRed [DecidableEq X] (hx : x ∈ F.image u ∩ F.image v)
    (hy : y ∈ F.image u ∩ F.image v) (ne : x ≠ y) : Red (M.L x y) := by
  obtain ⟨tx,hx⟩ := Finset.mem_inter.mp hx
  obtain ⟨ty,hy⟩ := Finset.mem_inter.mp hy
  obtain ⟨i,hi,ei⟩ := Finset.mem_image.mp tx
  obtain ⟨j,hj,ej⟩ := Finset.mem_image.mp ty
  obtain ⟨k,hk,ek⟩ := Finset.mem_image.mp hx
  obtain ⟨l,hl,el⟩ := Finset.mem_image.mp hy
  by_contra nr
  obtain ⟨z,p,q⟩ := commonTarget a.red nr
  have diff : i ≠ j := fun e ↦ ne (ei.symm.trans ((congrArg u e).trans ej))
  have e := a.uniqueHead size hi hj diff (ei.symm ▸ p) (ej.symm ▸ q) hk hl
    (ek.symm ▸ p) (el.symm ▸ q)
  exact ne (ek.symm.trans ((congrArg v e).trans el))

theorem overlapBound [DecidableEq X] : (F.image u ∩ F.image v).card ≤ 3 := by
  let S := F.image u ∩ F.image v
  change S.card ≤ 3
  rcases S.eq_empty_or_nonempty with e|⟨x,hx⟩
  · simp [e]
  have red (y) (hy : y ∈ S.erase x) : Red (M.L x y) :=
    a.overlapRed size hx (Finset.mem_of_mem_erase hy) (Finset.ne_of_mem_erase hy).symm
  have inj : Set.InjOn (M.L x) ↑(S.erase x) := by
    intro y hy z hz e
    by_contra ne
    exact comparable M (red y hy) rfl e.symm
      (a.overlapRed size (Finset.mem_of_mem_erase hy) (Finset.mem_of_mem_erase hz) ne)
  have sub : (S.erase x).image (M.L x) ⊆ {1,2} := by
    intro c m
    obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp m
    simpa [Red] using red y hy
  have b := Finset.card_le_card sub
  rw [Finset.card_image_of_injOn inj,Finset.card_erase_of_mem hx] at b
  simp at b
  omega

end RACatalog.S0N2.RA79.PageCover.Family
