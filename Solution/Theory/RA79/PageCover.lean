/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Solution.Theory.RA79.CutCover
public import Solution.Theory.RA79.CutPaletteTest
public import Solution.Theory.RA79.Signed

/-!
# A finite triangle cover or rectangles at both ends

If six colours are necessary, failure of a finite cover by sets of
cyclic completers gives a single independent cut. Its two sides admit
the rectangle construction in opposite directions.
-/

@[expose] public section
namespace RACatalog.S0N2.RA79
open Cslib.RelationAlgebra Deletion IndependentCut

private theorem weaken {X : Type*} {P Q : X → Prop} (a : Set.Infinite {p | P p})
    (m : ∀ p, P p → Q p) : Set.Infinite {p | Q p} :=
  Set.Infinite.mono (fun _ e ↦ m _ e) a

variable {X : Type*} (M : code.Rep X)

/-- A finite list of directed red edges such that every point
completes a cyclic red triangle on at least one of them. -/
def PageCover :=
  ∃ F : Finset X, ∀ z, ∃ i ∈ F, ∃ j ∈ F, M.L i j = 1 ∧ M.L j z = 1 ∧ M.L z i = 1

theorem outsideCover (no : ¬ PageCover M) (F : Finset X) :
    ∃ z ∉ F, NoPage M F z := by
  classical
  have get (z : X) : ∃ i j, M.L i j = 1 ∧ M.L j z = 1 ∧ M.L z i = 1 := by
    obtain ⟨i,zi,_⟩ := extreme M (.inl rfl) (.inl rfl) z ∅
    have iz := rev (.inl rfl) zi
    have ne : i ≠ z := by intro e; rw [e,M.L_self] at zi; contradiction
    obtain ⟨j,ij,jz⟩ := redPath M (.inl rfl) ne (by omega)
    exact ⟨i,j,ij,jz,zi⟩
  choose i j m using get
  by_contra! bad
  apply no
  refine ⟨F ∪ (F.image i ∪ F.image j),fun z ↦ ?_⟩
  by_cases e : z ∈ F
  · exact ⟨i z,Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ e)),
      j z,Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ e)),m z⟩
  have n := bad z e
  unfold NoPage Independent at n
  push Not at n
  obtain ⟨u,v,⟨a,r⟩,⟨c,s⟩,d⟩ := n
  rcases d with uv|uv
  · exact ⟨u,Finset.mem_union_left _ a,v,Finset.mem_union_left _ c,uv,redTriangle M uv r s⟩
  have vu : M.L v u = 1 := rev (.inr rfl) uv
  exact ⟨v,Finset.mem_union_left _ c,u,Finset.mem_union_left _ a,vu,redTriangle M vu s r⟩

/-- The same independent separator works for both blue directions. -/
theorem coverOrRectangles [Nonempty X] (six : ExactPalette M 6) :
    PageCover M ∨ ∃ L H W : X → Prop,
      (∀ x, L x ∨ H x ∨ W x) ∧ (∀ x y, H x → L y → M.L x y ≠ 3) ∧
      Independent M W ∧ ColoursOn M L 3 ∧ ColoursOn M H 3 ∧
      Set.Infinite {p | L p ∧ ¬ IntervalEdge.Flat M p ∧ Rectangle M H W 3 p} ∧
      Set.Infinite {p | H p ∧ ¬ IntervalEdge.Flat M p ∧ Rectangle M L W 4 p} := by
  classical
  apply or_iff_not_imp_left.mpr
  intro no
  obtain ⟨F,force⟩ := twoExits M six ∅
  obtain ⟨G,sub,test⟩ := cutExtensionTest M F
  obtain ⟨z,out,sparse⟩ := outsideCover M no G
  obtain ⟨⟨x,i,_,a,_⟩,⟨u,j,_,c,_⟩⟩ := force z (fun e ↦ out (sub e))
    (fun s t h m ↦ sparse s t ⟨sub h.1,h.2⟩ ⟨sub m.1,m.2⟩)
  obtain ⟨f,agree,cov,cut,ind,y,w⟩ := test z out sparse
  have l := (agree x i).symm.trans a
  have h := (agree u j).symm.trans c
  have low (q) (m : f q = 3) (r : Red (f q)) := rb r (.inl rfl) m
  have high (q) (m : f q = 4) (r : Red (f q)) := rb r (.inr rfl) m
  have swap (q) : f q = 4 ∨ f q = 3 ∨ Red (f q) := by simpa only [or_left_comm] using cov q
  have revCut (s t) (g : f s = 3) (d : f t = 4) (e : M.L s t = 4) :=
    cut t s d g (flip M (.inr rfl) e)
  exact ⟨_,_,_,cov,cut,ind,
    threeColours (.inr rfl) swap revCut ind high low h w l,
    threeColours (.inl rfl) cov cut ind low high l w h,
    weaken (rectangles (.inl rfl) cov cut ind low high l w h ∅)
      (fun _ e ↦ ⟨e.1.1,e.2.2⟩),
    weaken (rectangles (.inr rfl) swap revCut ind high low h w l ∅)
      (fun _ e ↦ ⟨e.1.1,e.2.2⟩)⟩

theorem catalogCoverOrRectangles [Nonempty X] {N : AtomicNetwork ra79 X} (sat : N.Saturated)
    {b : ℕ} (k : Blue b) :
    let R := sound.repOfNetwork sat
    ExactPalette R 6 → PageCover R ∨
      Set.Infinite {p | ¬ IntervalEdge.Flat R p ∧
        Rectangle R (fun _ ↦ True) (fun _ ↦ True) b p} := by
  intro R six
  rcases coverOrRectangles R six with c|⟨L,H,W,_,_,_,_,_,a,m⟩
  · exact .inl c
  have lift {P Q : X → Prop} {d p} (r : Rectangle R P Q d p) :
      Rectangle R (fun _ ↦ True) (fun _ ↦ True) d p := by
    obtain ⟨s,t,u,i,j,l,e⟩ := r
    exact ⟨s,t,u,i,j,l,fun h w ph th pw uw ↦ ⟨trivial,trivial,(e h w ph th pw uw).2.2⟩⟩
  right
  rcases k with rfl|rfl
  · exact weaken a fun _ e ↦ ⟨e.2.1,lift e.2.2⟩
  exact weaken m fun _ e ↦ ⟨e.2.1,lift e.2.2⟩

end RACatalog.S0N2.RA79
