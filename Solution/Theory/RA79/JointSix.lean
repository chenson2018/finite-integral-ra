/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Solution.Theory.RA79.FullOutside
public import Solution.Theory.RA79.LimitCut
public import Solution.Theory.RA79.BothOrders

/-! # A finite cover or cofinally many centres returning in both signs -/

@[expose] public section
namespace RACatalog.S0N2.RA79
open IndependentCut Deletion

variable {X : Type*} {M : code.Rep X} {W : X → Prop} [Nonempty X]

/-- The separator can be any independent limit of red neighbourhoods.
Its two sides are determined by a column extending that limit. -/
theorem PageCover.Limit.oftenBoth (lim : PageCover.Limit M W) (ind : Independent M W)
    (six : ExactPalette M 6) :
    ∃ f : X → ℕ, (∀ x, W x ↔ Red (f x)) ∧
      (∀ x, f x = 3 ∨ f x = 4 ∨ W x) ∧
      (∀ x y, f x = 4 → f y = 3 → M.L x y ≠ 3) ∧
      LinkedClasses M (fun x ↦ f x = 3) (fun x ↦ f x = 4) W 3 ∧
      ∃ b, Blue b ∧ OftenBetween M (fun x ↦ f x = b) W b
        (Both M (fun x ↦ f x = b) W b) ∧
        ∃ lt, OrderPair M (Both M (fun x ↦ f x = b) W b) b lt := by
  obtain ⟨f,eq,cov,cut,low,high,x,u,y,g,h,wy⟩ := lim.partition ind six
  have recurs := sixLinked (.inl rfl) cov cut ind low high wy h g six
  refine ⟨f,eq,cov,cut,recurs,?_⟩
  by_cases a : OftenBetween M (fun x ↦ f x = 3) W 3 (Both M (fun x ↦ f x = 3) W 3)
  · exact ⟨3,.inl rfl,a,bothOrders (.inl rfl) ind low cov cut wy h
      (fun e ↦ high _ h (e ▸ wy))⟩
  by_cases c : OftenBetween M (fun x ↦ f x = 4) W 4 (Both M (fun x ↦ f x = 4) W 4)
  · have swap (q) : f q = 4 ∨ f q = 3 ∨ W q := by simpa only [or_left_comm] using cov q
    have rc (s t) (l : f s = 3) (p : f t = 4) (e : M.L s t = 4) :=
      cut _ _ p l (flip M (.inr rfl) e)
    exact ⟨4,.inr rfl,c,bothOrders (.inr rfl) ind high swap rc wy g
      (fun e ↦ low _ g (e ▸ wy))⟩
  exfalso
  obtain ⟨k,diff⟩ := fiveOfFew (.inl rfl) cov cut ind low high wy h g a c
  obtain ⟨F,test⟩ := six.2
  obtain ⟨p,_,q,_,r,e⟩ := test k
  exact diff p q r e

theorem coverOrBoth (six : ExactPalette M 6) :
    PageCover M ∨ ∃ L H W : X → Prop, ∃ b, Blue b ∧ PageCover.Limit M W ∧
      Independent M W ∧ (∀ x, L x ∨ H x ∨ W x) ∧
      (∀ x y, H x → L y → M.L x y ≠ b) ∧
      (∀ x, L x → ¬ W x) ∧ (∀ x, H x → ¬ W x) ∧
      LinkedClasses M L H W b ∧
      (∀ i, Core M H W b i → ¬ Both M H W (7 - b) i) ∧
      (∀ p, Core M L W (7 - b) p → ¬ Both M L W b p) ∧
      OftenBetween M L W b (Both M L W b) ∧
      ∃ lt, OrderPair M (Both M L W b) b lt := by
  classical
  apply or_iff_not_imp_left.mpr
  intro no
  obtain ⟨W,lim,ind⟩ : ∃ W, PageCover.Limit M W ∧ Independent M W :=
    by_contra fun n ↦ no (PageCover.iff_no_independent_limit.mpr n)
  obtain ⟨f,eq,cov,cut,recurs,b,k,h⟩ := lim.oftenBoth ind six
  have low (q) (e : f q = 3) (w : W q) := rb ((eq q).mp w) (.inl rfl) e
  have high (q) (e : f q = 4) (w : W q) := rb ((eq q).mp w) (.inr rfl) e
  have swap (q) : f q = 4 ∨ f q = 3 ∨ W q := by simpa only [or_left_comm] using cov q
  have rc (s t) (l : f s = 3) (p : f t = 4) (e : M.L s t = 4) :=
    cut _ _ p l (flip M (.inr rfl) e)
  obtain ⟨_,_,_,_,fA,_,i,p,hi,ni,lp,_,_⟩ := recurs.2
  obtain ⟨w,ww,_⟩ := fA.exit i ni
  have uh (v) := noFullCore (.inl rfl) cov cut ind low high ww hi lp six (h := v)
  have ul (v) := noFullCore (.inr rfl) swap rc ind high low ww lp hi six (h := v)
  rcases k with rfl|rfl
  · exact ⟨_,_,W,3,.inl rfl,lim,ind,cov,cut,low,high,recurs,uh,ul,h⟩
  obtain ⟨⟨g,t,e⟩,A,B,d,r,a,c,i,p,u,n,l,m,ip⟩ := recurs
  have sw : SmallSides M (fun x ↦ f x = 4) (fun x ↦ f x = 3) W 4 :=
    ⟨t,g,e.symm⟩
  exact ⟨_,_,W,4,.inr rfl,lim,ind,swap,rc,high,low,⟨sw,B,A,_,rr r,c,
    by rw [rd r]; exact a,p,i,l,m,u,n,rev r ip⟩,ul,uh,h⟩

end RACatalog.S0N2.RA79
