/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Solution.Theory.RA79.PageCount

/-! # Three persistent pages with distinct tails and distinct heads -/

@[expose] public section
namespace RACatalog.S0N2.RA79.PageCover
open Deletion

variable {X ι : Type*} {M : code.Rep X} {d b : ℕ} {u v : ι → X} {F : Finset ι}

/-- The page contains points arbitrarily high in blue orientation b. -/
def Persistent (M : code.Rep X) (d b : ℕ) (u v : X) :=
  ∀ G : Finset X, ∃ z, OnPage M d u v z ∧ Extreme M G b z

theorem Persistent.reverse {x y : X} (r : Red d) (p : Persistent M d b x y) :
    Persistent M (3 - d) b y x := by
  intro G
  obtain ⟨z,h,t⟩ := p G
  exact ⟨z,h.reverse r,t⟩

namespace Family

variable (a : Family M d F u v) (k : Blue b)

/-- One finite test excludes all nonpersistent pages from the high region. -/
theorem persistentTest (M : code.Rep X) (d b : ℕ) (F : Finset ι) (u v : ι → X) :
    ∃ G : Finset X, ∀ i ∈ F, ∀ z, OnPage M d (u i) (v i) z → Extreme M G b z →
      Persistent M d b (u i) (v i) := by
  classical
  have test (i) : ∃ E : Finset X, ∀ z, OnPage M d (u i) (v i) z → Extreme M E b z →
      Persistent M d b (u i) (v i) := by
    by_cases p : Persistent M d b (u i) (v i)
    · exact ⟨∅,fun _ _ _ ↦ p⟩
    unfold Persistent at p
    push Not at p
    obtain ⟨E,h⟩ := p
    exact ⟨E,fun z m t ↦ (h z m t).elim⟩
  choose E h using test
  exact ⟨F.biUnion E,fun i m z p t ↦ h i z p fun x g ↦
    t x (Finset.mem_biUnion.mpr ⟨i,m,g⟩)⟩

include a k

theorem persistentAt (x : X) :
    ∃ i ∈ F, Persistent M d b (u i) (v i) ∧ u i ≠ x ∧ M.L x (u i) ≠ d ∧
      ¬ Red (M.L x (v i)) := by
  obtain ⟨G,test⟩ := persistentTest M d b F u v
  obtain ⟨z,xz,t⟩ := extreme M a.red k x G
  obtain ⟨i,m,p⟩ := a.cover z
  obtain ⟨h,n⟩ := p.avoids a.red xz
  refine ⟨i,m,test i m z p t,?_,n,h⟩
  rintro rfl
  exact h ((a.edge i m).symm ▸ a.red)

theorem avoidTails (x y : X) :
    ∃ i ∈ F, Persistent M d b (u i) (v i) ∧ u i ≠ x ∧ u i ≠ y := by
  by_cases r : Red (M.L x y)
  · by_cases e : M.L x y = d
    · obtain ⟨i,m,p,n,h,_⟩ := a.persistentAt k x
      exact ⟨i,m,p,n,fun g ↦ h (g.symm ▸ e)⟩
    have f : M.L y x = d := by
      have := rev r rfl
      have rd := a.red
      unfold Red at r rd
      omega
    obtain ⟨i,m,p,n,h,_⟩ := a.persistentAt k y
    exact ⟨i,m,p,fun g ↦ h (g.symm ▸ f),n⟩
  obtain ⟨w,xw,yw⟩ := commonTarget (rr a.red) r
  obtain ⟨i,m,p,_,h,_⟩ := a.persistentAt k w
  exact ⟨i,m,p,fun g ↦ h (g.symm ▸ ((rev (rr a.red) xw).trans (rd a.red))),
    fun g ↦ h (g.symm ▸ ((rev (rr a.red) yw).trans (rd a.red)))⟩

theorem avoidHeads (x y : X) :
    ∃ i ∈ F, Persistent M d b (u i) (v i) ∧ v i ≠ x ∧ v i ≠ y := by
  obtain ⟨i,m,p,n,h⟩ := a.reverse.avoidTails k x y
  exact ⟨i,m,rd a.red ▸ p.reverse (rr a.red),n,h⟩

theorem avoidMixed (x y : X) :
    ∃ i ∈ F, Persistent M d b (u i) (v i) ∧ u i ≠ x ∧ v i ≠ y := by
  by_cases r : Red (M.L x y)
  · obtain ⟨i,m,p,n,_,h⟩ := a.persistentAt k x
    exact ⟨i,m,p,n,fun g ↦ h (g.symm ▸ r)⟩
  obtain ⟨w,xw,yw⟩ := commonTarget (rr a.red) r
  obtain ⟨i,m,p,_,h,n⟩ := a.persistentAt k w
  exact ⟨i,m,p,fun g ↦ h (g.symm ▸ ((rev (rr a.red) xw).trans (rd a.red))),
    fun g ↦ n (g.symm ▸ reverseRed M (show Red (M.L y w) from yw.symm ▸ rr a.red))⟩

/-- Two disjoint edges can be augmented to a triple, possibly replacing
both. An edge avoiding their tails and one avoiding their heads leave
only the two mixed pairs of endpoints to check. -/
private theorem triple [Nonempty X] :
    ∃ i j l, (i ∈ F ∧ Persistent M d b (u i) (v i)) ∧
      (j ∈ F ∧ Persistent M d b (u j) (v j)) ∧
      (l ∈ F ∧ Persistent M d b (u l) (v l)) ∧
      u i ≠ u j ∧ u i ≠ u l ∧ u j ≠ u l ∧ v i ≠ v j ∧ v i ≠ v l ∧ v j ≠ v l := by
  obtain ⟨x⟩ := ‹Nonempty X›
  obtain ⟨i,mi,pi,_⟩ := a.persistentAt k x
  obtain ⟨j,mj,pj,ji,ji'⟩ := a.avoidMixed k (u i) (v i)
  obtain ⟨l,ml,pl,li,lj⟩ := a.avoidTails k (u i) (u j)
  obtain ⟨s,ms,ps,si,sj⟩ := a.avoidHeads k (v i) (v j)
  obtain ⟨t,mt,pt,ti,tj⟩ := a.avoidMixed k (u i) (v j)
  obtain ⟨w,mw,pw,wj,wi⟩ := a.avoidMixed k (u j) (v i)
  by_contra! bad
  have ijl := bad i j l ⟨mi,pi⟩ ⟨mj,pj⟩ ⟨ml,pl⟩
  have ijs := bad i j s ⟨mi,pi⟩ ⟨mj,pj⟩ ⟨ms,ps⟩
  have ils := bad i l s ⟨mi,pi⟩ ⟨ml,pl⟩ ⟨ms,ps⟩
  have jls := bad j l s ⟨mj,pj⟩ ⟨ml,pl⟩ ⟨ms,ps⟩
  have ijt := bad i j t ⟨mi,pi⟩ ⟨mj,pj⟩ ⟨mt,pt⟩
  have ilt := bad i l t ⟨mi,pi⟩ ⟨ml,pl⟩ ⟨mt,pt⟩
  have jst := bad j s t ⟨mj,pj⟩ ⟨ms,ps⟩ ⟨mt,pt⟩
  have lst := bad l s t ⟨ml,pl⟩ ⟨ms,ps⟩ ⟨mt,pt⟩
  have ijw := bad i j w ⟨mi,pi⟩ ⟨mj,pj⟩ ⟨mw,pw⟩
  have jlw := bad j l w ⟨mj,pj⟩ ⟨ml,pl⟩ ⟨mw,pw⟩
  have isw := bad i s w ⟨mi,pi⟩ ⟨ms,ps⟩ ⟨mw,pw⟩
  have lsw := bad l s w ⟨ml,pl⟩ ⟨ms,ps⟩ ⟨mw,pw⟩
  clear bad
  simp only [imp_iff_not_or,ne_eq,not_not] at ijl ijs ils jls ijt ilt jst lst ijw jlw isw lsw
  grind only

/-- At either blue end, three persistent edges form a matching between
the tail and head copies of the base. -/
theorem matching [Nonempty X] :
    ∃ E : Finset ι, E ⊆ F ∧ E.card = 3 ∧ Set.InjOn u E ∧ Set.InjOn v E ∧
      ∀ i ∈ E, Persistent M d b (u i) (v i) := by
  classical
  obtain ⟨i,j,l,⟨mi,pi⟩,⟨mj,pj⟩,⟨ml,pl⟩,a₁,a₂,a₃,b₁,b₂,b₃⟩ := a.triple k
  have ij : i ≠ j := fun e ↦ a₁ (congrArg u e)
  have il : i ≠ l := fun e ↦ a₂ (congrArg u e)
  have jl : j ≠ l := fun e ↦ a₃ (congrArg u e)
  refine ⟨{i,j,l},by simp [Finset.insert_subset_iff,mi,mj,ml],by simp [ij,il,jl],?_,?_,?_⟩
  · simp only [Set.InjOn,Finset.mem_coe,Finset.mem_insert,Finset.mem_singleton]
    grind only
  · simp only [Set.InjOn,Finset.mem_coe,Finset.mem_insert,Finset.mem_singleton]
    grind only
  simp [pi,pj,pl]

end Family
end RACatalog.S0N2.RA79.PageCover
