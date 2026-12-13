/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Solution.Theory.RA79.OffColours
public import Solution.Theory.RA79.Profiles

/-! # Extreme sets and their profiles off one vertex -/

@[expose] public section
namespace RACatalog.S0N2.RA79.OffPoint
open Cslib.RelationAlgebra

variable {X : Type*} {M : code.Rep X} {e : X} {k : X → Fin 3}

/-- A finite test for both extreme sets, valid simultaneously for all their points. -/
structure Cut (M : code.Rep X) (e : X) (k : X → Fin 3) where
  F : Finset X
  G : Finset X
  ordinary : ∀ ⦃x⦄, x ∈ F → x ≠ e
  mem : e ∈ G
  sub : F ⊆ G
  full : ∀ i, ∃ x ∈ F, k x = i
  order : ∀ l h, Extreme M G 4 l → Extreme M G 3 h →
    Red (M.L l h) ∨ M.L l h = 3
  test : ∀ l h w, Return M G l h w →
    (k w = k h ∧ Mixed M k F h ∧ Pure M k F l (k h)) ∨
    (k w = k l ∧ Mixed M k F l ∧ Pure M k F h (k l))
  low : ∀ l i, Extreme M G 4 l → Pure M k F l i → Isolated M e k i 3 l
  high : ∀ h i, Extreme M G 3 h → Pure M k F h i → Isolated M e k i 4 h

theorem cutExists (proper : OffPoint M e k) (two : Two M e k) (T : Finset X) :
    ∃ c : Cut M e k, (∀ ⦃x⦄, x ∈ T → x ≠ e → x ∈ c.F) ∧ T ⊆ c.G := by
  classical
  have : Nonempty X := ⟨e⟩
  obtain ⟨D,order⟩ := extremeOrder M
  obtain ⟨F,G,tf,tg,ord,mem,fg,full,test,low,high⟩ := colourCuts proper two (T ∪ D)
  have dg := Finset.subset_union_right.trans tg
  exact ⟨⟨F,G,ord,mem,fg,full,fun l h lo hi ↦ order l h (fun x m ↦ lo x (dg m))
    (fun x m ↦ hi x (dg m)),test,low,high⟩,fun _ m ↦ tf (Finset.mem_union_left _ m),
    Finset.subset_union_left.trans tg⟩

namespace Cut

variable (c : Cut M e k) {l h : X}

theorem low_ne (lo : Extreme M c.G 4 l) : l ≠ e := extreme_ne c.mem (.inr rfl) lo

theorem high_ne (hi : Extreme M c.G 3 h) : h ≠ e := extreme_ne c.mem (.inl rfl) hi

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
    · exact (c.low l _ lo p).1.2.2 h (c.high_ne hi) rfl e
    · exact (c.high h _ hi p).1.2.2 l (c.low_ne lo) rfl (flip M (.inl rfl) e)

theorem unique {z i j} (p : Pure M k c.F z i) (q : Pure M k c.F z j) : i = j := by
  obtain ⟨x,hx,e⟩ := c.full i
  exact e.symm.trans ((q x hx).mp ((p x hx).mpr e))

theorem lowCross {i} (lo : Extreme M c.G 4 l) (p : Pure M k c.F l i)
    (hi : Extreme M c.G 3 h) : Red (M.L l h) ↔ k h = i := by
  constructor
  · intro r
    exact c.unique (((c.cross lo hi).mp r).resolve_right fun t ↦ exclusive M p t.1).2 p
  · exact fun e ↦ (c.order l h lo hi).resolve_right ((c.low l _ lo p).1.2.2 h (c.high_ne hi) e)

theorem highCross {i} (hi : Extreme M c.G 3 h) (p : Pure M k c.F h i)
    (lo : Extreme M c.G 4 l) : Red (M.L l h) ↔ k l = i := by
  constructor
  · intro r
    exact c.unique (((c.cross lo hi).mp r).resolve_left fun t ↦ exclusive M p t.1).2 p
  · exact fun e ↦ (c.order l h lo hi).resolve_right fun t ↦
      (c.high h _ hi p).1.2.2 l (c.low_ne lo) e (flip M (.inl rfl) t)


abbrev Side (u : Bool) (x : X) := Extreme M c.G (if u then 3 else 4) x

def profile (u : Bool) (i j : Fin 3) :=
  ∃ x, c.Side u x ∧ k x = i ∧ Pure M k c.F x j

private theorem chooseSide (u : Bool) (x : X) :
    ∃ y, M.L x y = 1 ∧ c.Side u y :=
  extreme M (.inl rfl) (by cases u <;> simp) x c.G

theorem link {u : Bool} {x y} (sx : c.Side u x) (sy : c.Side (!u) y) :
    Red (M.L x y) ↔ (Mixed M k c.F y ∧ Pure M k c.F x (k y)) ∨
      (Mixed M k c.F x ∧ Pure M k c.F y (k x)) := by
  cases u
  · exact c.cross sx sy
  · rw [show Red (M.L x y) ↔ Red (M.L y x) from ⟨reverseRed M,reverseRed M⟩,or_comm]
    exact c.cross sy sx

theorem pureLink {u : Bool} {x y i} (sx : c.Side u x) (sy : c.Side (!u) y)
    (p : Pure M k c.F x i) : Red (M.L x y) ↔ k y = i := by
  cases u
  · exact c.lowCross sx p sy
  · exact (Iff.intro (reverseRed M) (reverseRed M)).trans (c.highCross sx p sy)

theorem side_ne {u x} (s : c.Side u x) : x ≠ e :=
  extreme_ne c.mem (by cases u <;> simp) s

private theorem separate (u : Bool) :
    ∀ i j t, c.profile u i j → ¬ c.profile (!u) t i := by
  rintro i j t ⟨x,sx,hx,p⟩ ⟨y,sy,_,q⟩
  have r := (c.pureLink sy (by simpa using sx) q).mpr hx
  rcases (c.link sx sy).mp (reverseRed M r) with a | b
  · exact exclusive M q a.1
  · exact exclusive M p b.1

variable (proper : OffPoint M e k) (two : Two M e k)
include proper

theorem irreflexive (u : Bool) (i : Fin 3) : ¬ c.profile u i i := by
  rintro ⟨x,sx,hx,p⟩
  obtain ⟨y,hy,yi⟩ := c.full i
  exact proper (c.ordinary hy) (c.side_ne sx) ((p y hy).mpr yi) (yi.trans hx.symm)

include two

-- The new large test contains the old one. Only its ordinary points
-- are needed for restricting the new pure endpoint to the old test.
private theorem atPoint (u : Bool) {y : X} (oy : y ≠ e) :
    ∃ z, c.Side u z ∧ M.L y z = 1 ∧
      (c.profile u (k z) (k y) ∨ ∃ r, c.profile (!u) r (k z)) := by
  classical
  obtain ⟨d,sub,inc⟩ := cutExists proper two (insert y c.G)
  obtain ⟨z,yz,sz⟩ := d.chooseSide u y
  obtain ⟨w,zw,sw⟩ := d.chooseSide (!u) z
  have cg : c.G ⊆ d.G := (Finset.subset_insert _ _).trans inc
  have cf : c.F ⊆ d.F := fun _ h ↦ sub (Finset.mem_insert_of_mem (c.sub h)) (c.ordinary h)
  have down {v x} (s : d.Side v x) : c.Side v x := fun a m ↦ s a (cg m)
  refine ⟨z,down sz,yz,?_⟩
  rcases (d.link sz sw).mp (.inl zw) with ⟨_,p⟩ | ⟨_,p⟩
  · have eq := (p y (sub (Finset.mem_insert_self _ _) oy)).mp (.inl yz)
    exact .inl ⟨z,down sz,rfl,by rw [eq]; exact fun a m ↦ p a (cf m)⟩
  · exact .inr ⟨_,w,down sw,rfl,fun a m ↦ p a (cf m)⟩

private theorem contacts (u : Bool) :
    ∀ i, (∃ j, c.profile u j i) ∨ ∃ j t, c.profile (!u) j t ∧ t ≠ i := by
  intro i
  obtain ⟨x,fx,hx⟩ := c.full i
  obtain ⟨z,sz,xz,d⟩ := c.atPoint proper two u (c.ordinary fx)
  rw [← hx]
  exact d.imp (fun a ↦ ⟨_,a⟩) fun ⟨_,a⟩ ↦
    ⟨_,_,a,(proper (c.ordinary fx) (c.side_ne sz) (.inl xz)).symm⟩

private theorem shifts (u : Bool) :
    ∀ i j t, c.profile u i j → t ≠ i → t ≠ j →
      (∃ r, c.profile u r i) ∨ c.profile (!u) i t := by
  rintro i j t ⟨x,sx,hx,p⟩ ti tj
  obtain ⟨y,oy,hy,xy⟩ := proper.signed (c.side_ne sx)
    (show k x ≠ t by rw [hx]; exact ti.symm) (.inr rfl)
  have yx : M.L y x = 1 := by rw [M.L_conv sound.lawful x y,xy]; rfl
  obtain ⟨z,sz,yz,d⟩ := c.atPoint proper two (!u) oy
  have nj : k z ≠ j := fun h ↦ comparable M (.inl rfl) yx yz ((c.pureLink sx sz p).mpr h)
  have nt : k z ≠ t := fun h ↦ proper oy (c.side_ne sz) (.inl yz) (hy.trans h.symm)
  have eq : k z = i := by
    have ij : i ≠ j := by
      rintro rfl
      exact c.irreflexive proper u i ⟨x,sx,hx,p⟩
    omega
  rw [eq,hy,Bool.not_not] at d
  exact d.symm

/-- Deleting a point preserves the three alternatives for the profiles. -/
theorem classification :
    RA79.Cut.shapes (c.profile false) (c.profile true) ∨
      RA79.Cut.shapes (c.profile true) (c.profile false) :=
  RA79.Cut.profileShapes c.profile (c.irreflexive proper) c.separate
    (c.contacts proper two) (c.shifts proper two)

end Cut
end RACatalog.S0N2.RA79.OffPoint
