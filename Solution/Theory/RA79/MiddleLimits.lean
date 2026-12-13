/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Solution.Theory.RA79.MiddleTwo
public import Solution.Theory.RA79.PageMatching
public import Solution.Theory.RA79.PageTriple

/-! # Persistent triples of pages and the tails forced by the middle page -/

@[expose] public section
namespace RACatalog.S0N2.RA79.PageCover
open Deletion
variable {X ι : Type*} {M : code.Rep X} {d e : ℕ} {F : Finset ι} {u v : ι → X}
  {G E : Finset X} {l h w x y z : X}

/-- The union of the two signed red neighbourhoods defining a page. -/
def EitherSide (M : code.Rep X) (d : ℕ) (x y z : X) :=
  M.L y z = d ∨ M.L z x = d

theorem Window.pageBound (a : Window M E G) (r : Red d) (m : x ∈ E) (n : y ∈ E)
    (ret : Return M G l h w) (p : OnPage M d x y w) (s : EitherSide M d x y z)
    {b : ℕ} (k : Blue b) (hi : Extreme M G b z) : M.L w z = b := by
  rcases s with t|t
  · exact a.bound ret y n (p.1.symm ▸ r) z (t.trans p.1.symm) b k hi
  exact a.bound ret x m (reverseRed M (p.2.symm ▸ r)) z
    ((rev r t).trans (rev r p.2).symm) b k hi

/-- A fixed triple works over all finite tests, preserving extra
conditions on the return at every tested point. -/
def Recurs (M : code.Rep X) (d : ℕ) (u v : ι → X) (i j k : ι)
    (P : X → X → X → X → Prop) :=
  ∀ D : Finset X, ∃ l h w, Return M D l h w ∧
    OnPage M d (u i) (v i) l ∧ OnPage M d (u j) (v j) h ∧ OnPage M d (u k) (v k) w ∧
    ∀ t ∈ D, P t l h w

variable {P : X → X → X → X → Prop} {i j k : ι}

theorem Recurs.ends (p : Recurs M d u v i j k P) :
    Persistent M d 4 (u i) (v i) ∧ Persistent M d 3 (u j) (v j) := by
  constructor
  · intro D
    obtain ⟨l,_,_,r,s,_⟩ := p D
    exact ⟨l,s,r.low⟩
  intro D
  obtain ⟨_,h,_,r,_,s,_⟩ := p D
  exact ⟨h,s,r.high⟩

namespace Family
variable (a : Family M d F u v)
include a

theorem recurring (realize : ∀ D : Finset X, ∃ l h w, Return M D l h w ∧
    ∀ t ∈ D, P t l h w) :
    ∃ i ∈ F, ∃ j ∈ F, ∃ k ∈ F, Recurs M d u v i j k P ∧
      (u i ≠ u j ∧ v i ≠ v j) ∧ (u i ≠ u k ∧ v i ≠ v k) ∧
      (u j ≠ u k ∧ v j ≠ v k) := by
  classical
  have all : ∃ i j k : ↥F, Recurs M d u v i j k P := by
    by_contra! no
    unfold Recurs at no
    push Not at no
    choose D bad using no
    let B := Finset.univ.biUnion fun i ↦ Finset.univ.biUnion fun j ↦ Finset.univ.biUnion (D i j)
    obtain ⟨l,h,w,r,e⟩ := realize B
    obtain ⟨i,mi,p⟩ := a.cover l
    obtain ⟨j,mj,q⟩ := a.cover h
    obtain ⟨k,mk,s⟩ := a.cover w
    have sub : D ⟨i,mi⟩ ⟨j,mj⟩ ⟨k,mk⟩ ⊆ B := fun _ m ↦ Finset.mem_biUnion.mpr
      ⟨_,Finset.mem_univ _,Finset.mem_biUnion.mpr ⟨_,Finset.mem_univ _,
        Finset.mem_biUnion.mpr ⟨_,Finset.mem_univ _,m⟩⟩⟩
    obtain ⟨t,m,n⟩ := bad ⟨i,mi⟩ ⟨j,mj⟩ ⟨k,mk⟩ l h w (smallerReturn r sub) p q s
    exact n (e t (sub m))
  obtain ⟨⟨i,mi⟩,⟨j,mj⟩,⟨k,mk⟩,recurs⟩ := all
  obtain ⟨G,_,test⟩ := a.tripleTest ∅
  obtain ⟨l,h,w,r,p,q,s,_⟩ := recurs G
  exact ⟨i,mi,j,mj,k,mk,recurs,test G (Finset.Subset.refl _) l h w r i mi j mj k mk p q s⟩

/-- The same finite test works for all limiting pairs. Both signed
neighbourhoods of one middle page contribute entire tails at both ends. -/
theorem limitTails [Nonempty X] :
    ∃ G : Finset X, ∀ A B : X → Prop,
      (∀ D : Finset X, ∃ l h w, Return M D l h w ∧ ∀ t ∈ D,
        (A t ↔ Red (M.L t l)) ∧ (B t ↔ Red (M.L t h))) →
      ∃ i ∈ F, ∃ j ∈ F, ∃ k ∈ F,
        Recurs M d u v i j k (fun t l h _ ↦
          (A t ↔ Red (M.L t l)) ∧ (B t ↔ Red (M.L t h))) ∧
        ∀ z, EitherSide M d (u k) (v k) z →
          (Extreme M G 4 z → A z) ∧ (Extreme M G 3 z → B z) := by
  classical
  obtain ⟨G,g⟩ := window M (F.image u ∪ F.image v)
  refine ⟨G,fun A B test ↦ ?_⟩
  obtain ⟨i,mi,j,mj,k,mk,p,_⟩ := a.recurring
    (P := fun t l h _ ↦ (A t ↔ Red (M.L t l)) ∧ (B t ↔ Red (M.L t h))) test
  refine ⟨i,mi,j,mj,k,mk,p,fun z side ↦ ?_⟩
  obtain ⟨l,h,w,r,_,_,s,e⟩ := p (insert z G)
  have m := Finset.mem_insert_self z G
  have hit (b : ℕ) := g.pageBound (b := b) a.red
    (Finset.mem_union_left _ (Finset.mem_image_of_mem u mk))
    (Finset.mem_union_right _ (Finset.mem_image_of_mem v mk))
    (smallerReturn r (Finset.subset_insert _ _)) s side
  constructor
  · intro lo
    apply (e z m).1.mpr
    by_contra nr
    have zw : M.L z w = 3 := flip M (.inr rfl) (hit _ (.inr rfl) lo)
    have := step M (.inl rfl) zw r.down nr
    have := (r.low z m).resolve_left nr
    omega
  intro hi
  apply (e z m).2.mpr
  by_contra nr
  exact tri (.inl rfl) r.up (hit _ (.inl rfl) hi) ((r.high z m).resolve_left nr)

end Family
end RACatalog.S0N2.RA79.PageCover
