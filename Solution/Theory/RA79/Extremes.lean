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


/-- A component is indexed by a colour and the side having that colour.
The Boolean is true when that side is high. -/
def Class (upper : Bool) (t : Fin 3 × Bool) (z : X) :=
  if t.2 = upper then Mixed M k c.F z ∧ k z = t.1 else Pure M k c.F z t.1

theorem uniqueClass {u s t z} (a : c.Class u s z) (b : c.Class u t z) : s = t := by
  obtain ⟨i,e⟩ := s
  obtain ⟨j,d⟩ := t
  cases u <;> cases e <;> cases d <;>
    simp only [Class, Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte,
      Prod.mk.injEq, and_true] at a b ⊢
  all_goals first
    | exact a.2.symm.trans b.2
    | exact c.unique a b
    | exact (exclusive M a b.1).elim
    | exact (exclusive M b a.1).elim

theorem commonClass (lo : Extreme M c.G 4 l) (hi : Extreme M c.G 3 h) :
    Red (M.L l h) ↔ ∃ t, c.Class false t l ∧ c.Class true t h := by
  rw [c.cross lo hi]
  constructor
  · rintro (⟨m,p⟩ | ⟨m,p⟩)
    · exact ⟨(k h,true),p,m,rfl⟩
    · exact ⟨(k l,false),⟨m,rfl⟩,p⟩
  · rintro ⟨⟨i,b⟩,a,d⟩
    cases b <;> simp only [Class, Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte] at a d
    · exact .inr ⟨a.1,by rw [a.2]; exact d⟩
    · exact .inl ⟨d.1,by rw [d.2]; exact a⟩

theorem tagged {u z} (e : Extreme M c.G (if u = true then 3 else 4) z) :
    ∃! t, c.Class u t z := by
  suffices ∃ t, c.Class u t z by
    obtain ⟨t,h⟩ := this
    exact ⟨t,h,fun _ a ↦ c.uniqueClass a h⟩
  cases u
  · obtain ⟨y,zy,hi⟩ := extreme M (.inl rfl) (.inl rfl) z c.G
    obtain ⟨t,a,_⟩ := (c.commonClass e hi).mp (.inl zy)
    exact ⟨t,a⟩
  · obtain ⟨y,zy,lo⟩ := extreme M (.inl rfl) (.inr rfl) z c.G
    obtain ⟨t,_,b⟩ := (c.commonClass lo e).mp (reverseRed M (.inl zy))
    exact ⟨t,b⟩

/-- Every component occurring at this cut persists on both sides after
enlarging the finite test, with either prescribed red sign at the old point. -/
theorem persists {u z t a} (e : Extreme M c.G (if u = true then 3 else 4) z)
    (cl : c.Class u t z) (ra : Red a) (D : Finset X) :
    ∃ y, Extreme M c.G (if u = true then 4 else 3) y ∧
      Extreme M D (if u = true then 4 else 3) y ∧ c.Class (!u) t y ∧ M.L z y = a := by
  classical
  obtain ⟨y,zy,all⟩ := extreme M ra
    (show (if u = true then 4 else 3) = 3 ∨ (if u = true then 4 else 3) = 4 by cases u <;> simp)
    z (c.G ∪ D)
  have ey : Extreme M c.G (if u = true then 4 else 3) y :=
    fun x hx ↦ all x (Finset.mem_union_left _ hx)
  refine ⟨y,ey,fun x hx ↦ all x (Finset.mem_union_right _ hx),?_,zy⟩
  have r : Red (M.L z y) := zy.symm ▸ ra
  cases u
  · obtain ⟨s,p,q⟩ := (c.commonClass e ey).mp r
    exact c.uniqueClass p cl ▸ q
  · obtain ⟨s,p,q⟩ := (c.commonClass ey e).mp (reverseRed M r)
    exact c.uniqueClass q cl ▸ p

/-- Each side of a component is a blue chain. -/
theorem chain {u t} :
    Independent M (fun z ↦ Extreme M c.G (if u = true then 3 else 4) z ∧ c.Class u t z) := by
  intro x y hx hy r
  obtain ⟨z,ez,_,cz,xz⟩ := c.persists hx.1 hx.2 r ∅
  have nr := comparable M r rfl xz
  cases u
  · exact nr ((c.commonClass hy.1 ez).mpr ⟨t,hy.2,cz⟩)
  · exact nr (reverseRed M ((c.commonClass ez hy.1).mpr ⟨t,cz,hy.2⟩))

theorem complete {l' h'} (lo : Extreme M c.G 4 l) (lo' : Extreme M c.G 4 l')
    (hi : Extreme M c.G 3 h) (hi' : Extreme M c.G 3 h')
    (a : Red (M.L l h)) (b : Red (M.L l' h)) (d : Red (M.L l' h')) :
    Red (M.L l h') := by
  obtain ⟨s,x,y⟩ := (c.commonClass lo hi).mp a
  obtain ⟨t,z,w⟩ := (c.commonClass lo' hi).mp b
  obtain ⟨u,p,q⟩ := (c.commonClass lo' hi').mp d
  have eq := (c.uniqueClass y w).trans (c.uniqueClass z p)
  exact (c.commonClass lo hi').mpr ⟨u,eq ▸ x,q⟩

end Cut

end RACatalog.S0N2.RA79
