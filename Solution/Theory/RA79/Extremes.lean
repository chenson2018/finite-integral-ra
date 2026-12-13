/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import Solution.Theory.RA79.Colours
import Mathlib.Order.Filter.Ultrafilter.Basic
import Mathlib.Order.Filter.AtTopBot.Finset

/-!
# The two extreme sets in 79₈₃
-/

@[expose] public section

namespace RACatalog.S0N2.RA79

open Cslib.RelationAlgebra Filter

variable {X : Type*} (M : code.Rep X)

/-- No two red neighbourhoods together can cover even this finite set. -/
theorem uncoveredAway [Nonempty X] (E : Finset X) :
    ∃ F : Finset X, Disjoint F E ∧ ∀ a b, ∃ x ∈ F, ¬ Red (M.L x a) ∧ ¬ Red (M.L x b) := by
  classical
  by_contra! no
  choose a b cov using fun F : Finset X ↦ no (F \ E)
    (Finset.disjoint_left.mpr fun _ h ↦ (Finset.mem_sdiff.mp h).2)
  let U := Ultrafilter.of (atTop : Filter (Finset X))
  let f : Filter (Finset X) := U
  have : f.NeBot := inferInstanceAs (U : Filter (Finset X)).NeBot
  let P (p : Finset X → X) (x : X) := ∀ᶠ F in f, Red (M.L x (p F))
  have block (p) : Block M (P p) := limitBlock M (f := f) p fun _ h ↦ h
  refine noCofiniteCover M E ?_ (block a) (block b)
  intro x out
  by_cases ax : P a x
  · exact .inl ax
  have miss : ∀ᶠ F in f, ¬ Red (M.L x (a F)) :=
    Ultrafilter.frequently_iff_eventually.mp (not_eventually.mp ax)
  have large : ∀ᶠ F in f, ({x} : Finset X) ⊆ F :=
    (eventually_ge_atTop _).filter_mono (Ultrafilter.of_le _)
  exact .inr ((large.and miss).mono fun F h ↦ cov F x
    (Finset.mem_sdiff.mpr ⟨h.1 (Finset.mem_singleton_self _),out⟩) h.2)

/-- No two red neighbourhoods together can cover even this finite set. -/
theorem uncovered [Nonempty X] :
    ∃ F : Finset X, ∀ a b, ∃ x ∈ F, ¬ Red (M.L x a) ∧ ¬ Red (M.L x b) := by
  obtain ⟨F,_,test⟩ := uncoveredAway M ∅
  exact ⟨F,test⟩

/-- For b = 3 this is the upper extreme set. For b = 4 it is the lower one. -/
def Extreme (G : Finset X) (b : ℕ) (z : X) :=
  ∀ x ∈ G, Red (M.L x z) ∨ M.L x z = b

theorem extremeOrder [Nonempty X] :
    ∃ G : Finset X, ∀ l h, Extreme M G 4 l → Extreme M G 3 h →
      Red (M.L l h) ∨ M.L l h = 3 := by
  obtain ⟨G,test⟩ := uncovered M
  refine ⟨G,fun l h lo hi ↦ ?_⟩
  obtain ⟨x,hx,nl,nh⟩ := test l h
  exact or_iff_not_imp_left.mpr (step M (.inl rfl)
    (flip M (.inr rfl) ((lo x hx).resolve_left nl)) ((hi x hx).resolve_left nh))

variable {k : X → Fin 3} (proper : ProperThree M k)

/-- A finite test for both extreme sets, valid simultaneously for all their points. -/
structure Cut (k : X → Fin 3) where
  F : Finset X
  G : Finset X
  sub : F ⊆ G
  full : ∀ i, ∃ x ∈ F, k x = i
  order : ∀ l h, Extreme M G 4 l → Extreme M G 3 h →
    Red (M.L l h) ∨ M.L l h = 3
  test : ∀ l h w, Return M G l h w →
    (k w = k h ∧ Mixed M k F h ∧ Pure M k F l (k h)) ∨
    (k w = k l ∧ Mixed M k F l ∧ Pure M k F h (k l))
  low : ∀ l i, Extreme M G 4 l → Pure M k F l i → Isolated M k i 3 l
  high : ∀ h i, Extreme M G 3 h → Pure M k F h i → Isolated M k i 4 h

include proper in
theorem cutExists [Nonempty X] (T : Finset X) : ∃ c : Cut M k, T ⊆ c.F := by
  classical
  obtain ⟨D,order⟩ := extremeOrder M
  obtain ⟨F,G,tf,fg,full,test,low,high⟩ := colourCuts M proper (T ∪ D)
  have dg := (Finset.subset_union_right.trans tf).trans fg
  exact ⟨⟨F,G,fg,full,fun l h lo hi ↦ order l h (fun x e ↦ lo x (dg e))
    (fun x e ↦ hi x (dg e)),test,low,high⟩,Finset.subset_union_left.trans tf⟩

namespace Cut

variable {M} (c : Cut M k) {l h : X}

theorem cross (lo : Extreme M c.G 4 l) (hi : Extreme M c.G 3 h) :
    Red (M.L l h) ↔ (Mixed M k c.F h ∧ Pure M k c.F l (k h)) ∨
      (Mixed M k c.F l ∧ Pure M k c.F h (k l)) := by
  constructor
  · intro r
    obtain ⟨w,hw,wl⟩ := middle M (.inl rfl) (reverseRed M r)
    exact (c.test l h w ⟨r,hw,wl,lo,hi⟩).imp And.right And.right
  · intro d
    apply (c.order l h lo hi).resolve_right
    intro e
    rcases d with ⟨_,p⟩ | ⟨_,p⟩
    · exact (c.low l _ lo p).1.2 h rfl e
    · exact (c.high h _ hi p).1.2 l rfl (flip M (.inl rfl) e)

theorem unique {z i j} (p : Pure M k c.F z i) (q : Pure M k c.F z j) : i = j := by
  obtain ⟨x,hx,e⟩ := c.full i
  exact e.symm.trans ((q x hx).mp ((p x hx).mpr e))

theorem lowCross {i} (lo : Extreme M c.G 4 l) (p : Pure M k c.F l i)
    (hi : Extreme M c.G 3 h) : Red (M.L l h) ↔ k h = i := by
  constructor
  · intro r
    exact c.unique (((c.cross lo hi).mp r).resolve_right fun t ↦ exclusive M p t.1).2 p
  · exact fun e ↦ (c.order l h lo hi).resolve_right ((c.low l _ lo p).1.2 h e)

theorem highCross {i} (hi : Extreme M c.G 3 h) (p : Pure M k c.F h i)
    (lo : Extreme M c.G 4 l) : Red (M.L l h) ↔ k l = i := by
  constructor
  · intro r
    exact c.unique (((c.cross lo hi).mp r).resolve_left fun t ↦ exclusive M p t.1).2 p
  · exact fun e ↦ (c.order l h lo hi).resolve_right fun t ↦
      (c.high h _ hi p).1.2 l e (flip M (.inl rfl) t)

end Cut

end RACatalog.S0N2.RA79
