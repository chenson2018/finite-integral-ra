/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Solution.Theory.RA79.BothOrders

/-! # Red neighbourhoods above the middle of an inversion triple -/

@[expose] public section
namespace RACatalog.S0N2.RA79.IndependentCut.OrderPair
open Deletion

variable {X : Type*} {M : code.Rep X} {b : ℕ} {A : X → Prop}
  {lt : Bool → X → X → Prop} {x y z : X}

/-- The centre has a red predecessor in each order. These are
precisely the possible middle points of a red triangle. -/
def Middle (M : code.Rep X) (A : X → Prop) (lt : Bool → X → X → Prop) (x : X) :=
  A x ∧ ∀ i, ∃ y, A y ∧ Red (M.L x y) ∧ lt i y x

def Mixed (M : code.Rep X) (A : X → Prop) (y : X) :=
  ∀ d, Red d → ∃ z, A z ∧ M.L y z = d

variable (o : OrderPair M A b lt) (k : Blue b)
include o k

theorem front {i : Bool} (a : A x) (m : A y) (r : Red (M.L x y)) (yx : lt i y x) :
    (∀ z, A z → M.L x z = M.L x y → lt i z x) ∧
      Block M (fun z ↦ A z ∧ (x = z ∨ lt i x z)) := by
  obtain ⟨j,s,g⟩ := o.sign _ _ a r
  have eq : j = i := by
    by_contra n
    apply rb (reverseRed M r) k
    apply (o.agree y x m a).mpr
    intro l
    have e : l = i ∨ l = j := by cases i <;> cases j <;> cases l <;> simp at n ⊢
    rcases e with rfl|rfl
    · exact yx
    exact s y m rfl
  exact eq ▸ (show (∀ z, A z → M.L x z = M.L x y → lt j z x) ∧
      Block M (fun z ↦ A z ∧ (x = z ∨ lt j x z)) from ⟨s,g⟩)

theorem mixed (mid : Middle M A lt x) : Mixed M A x := by
  obtain ⟨y,a,r,yx⟩ := mid.2 false
  obtain ⟨z,c,s,zx⟩ := mid.2 true
  have ne : M.L x z ≠ M.L x y := by
    intro e
    apply rb (reverseRed M s) k
    apply (o.agree z x c mid.1).mpr
    rintro (_|_)
    · exact (front o k mid.1 a r yx).1 z c e
    exact zx
  intro d h
  by_cases e : M.L x y = d
  · exact ⟨y,a,e⟩
  exact ⟨z,c,by unfold Red at r s h; omega⟩

theorem finalBlocks (mid : Middle M A lt x) (i : Bool) :
    Block M (fun z ↦ A z ∧ (x = z ∨ lt i x z)) := by
  obtain ⟨y,a,r,yx⟩ := mid.2 i
  exact (front o k mid.1 a r yx).2

/-- Every red neighbour of a mixed point above the middle point is
also red to the middle point. In particular the red neighbourhoods
of successive middle points are nested. -/
theorem nested (mid : Middle M A lt x) (ay : A y) (mix : Mixed M A y)
    (xy : M.L x y = b) (az : A z) (yz : Red (M.L y z)) : Red (M.L x z) := by
  have low (i) := (o.agree x y mid.1 ay).mp xy i
  have before {t} (a : A t) (r : Red (M.L y t)) : ∃ i, lt i x t := by
    by_contra! no
    have ne : t ≠ x := by rintro rfl; exact rb (reverseRed M r) k xy
    exact rb (reverseRed M r) k ((o.agree t y a ay).mpr fun i ↦
      o.trans _ _ _ _ a mid.1 ay ((o.total i _ _ a mid.1 ne).resolve_right (no i)) (low i))
  by_contra nr
  obtain ⟨i,xz⟩ := before az yz
  have ne : x ≠ z := by rintro rfl; exact o.irrefl i _ mid.1 xz
  have all (j) : lt j x z := by
    by_contra n
    have no : M.L x z ≠ b := fun e ↦ n ((o.agree x z mid.1 az).mp e j)
    have nz := mt (M.eq_zero_iff _ _).mp ne
    have lim : M.L x z < 5 := M.lt _ _
    have back := (flip M (br k) (show M.L x z = 7 - b by unfold Red Blue at *; omega)).trans (bd k)
    exact o.irrefl i _ mid.1 (o.trans _ _ _ _ mid.1 az mid.1 xz ((o.agree _ _ az mid.1).mp back i))
  obtain ⟨t,at',yt⟩ := mix _ (rr yz)
  obtain ⟨j,xt⟩ := before at' (yt.symm ▸ rr yz)
  obtain ⟨d,r,miss⟩ := finalBlocks o k mid j y ⟨ay,.inr (low j)⟩
  have a := miss z ⟨az,.inr (all j)⟩
  have c := miss t ⟨at',.inr xt⟩
  unfold Red at r yz
  omega

theorem invert {i : Bool} (a : A x) (m : A y) (r : Red (M.L x y))
    (xy : lt i x y) : lt (!i) y x := by
  have ne : x ≠ y := by rintro rfl; exact o.irrefl _ _ a xy
  apply (o.total _ _ _ m a ne.symm).resolve_right
  intro e
  exact rb r k ((o.agree x y a m).mpr fun j ↦ by
    cases i <;> cases j <;> first | exact xy | exact e)

theorem inversionRed {i : Bool} (a : A x) (m : A y)
    (xy : lt i x y) (yx : lt (!i) y x) : Red (M.L x y) := by
  have ne : x ≠ y := by rintro rfl; exact o.irrefl _ _ a xy
  have no : M.L x y ≠ b := fun e ↦ o.irrefl _ _ a
    (o.trans _ _ _ _ a m a ((o.agree x y a m).mp e _) yx)
  have miss : M.L x y ≠ 7 - b := fun e ↦ o.irrefl _ _ a
    (o.trans _ _ _ _ a m a xy ((o.agree y x m a).mp ((flip M (br k) e).trans (bd k)) _))
  have nz := mt (M.eq_zero_iff _ _).mp ne
  have lim : M.L x y < 5 := M.lt _ _
  unfold Red Blue at *
  omega

theorem complete (mid : Middle M A lt y) (az : A z) (yz : Red (M.L y z)) :
    ∃ t, A t ∧ Red (M.L y t) ∧ Red (M.L z t) := by
  obtain ⟨i,s,_⟩ := o.sign _ _ mid.1 yz
  obtain ⟨t,a,r,ty⟩ := mid.2 (!i)
  have yt := invert o k a mid.1 (reverseRed M r) ty
  rw [Bool.not_not] at yt
  have zy := s z az rfl
  exact ⟨t,a,r,inversionRed o k az a (o.trans i _ _ _ az mid.1 a zy yt)
    (o.trans _ _ _ _ a mid.1 az ty (invert o k az mid.1 (reverseRed M yz) zy))⟩

theorem independent : Independent M (Middle M A lt) := by
  intro x y a m r
  obtain ⟨i,s,_⟩ := o.sign _ _ m.1 (reverseRed M r)
  have xy := s x a.1 rfl
  obtain ⟨z,c,h,zy⟩ := m.2 (!i)
  have yz := invert o k c m.1 (reverseRed M h) zy
  rw [Bool.not_not] at yz
  have xz := o.trans _ _ _ _ a.1 m.1 c xy yz
  have edge := inversionRed o k a.1 c xz (o.trans _ _ _ _ c m.1 a.1 zy (invert o k a.1 m.1 r xy))
  obtain ⟨d,f,t⟩ := finalBlocks o k a i x ⟨a.1,.inl rfl⟩
  have e := t y ⟨m.1,.inr xy⟩
  have g := t z ⟨c,.inr xz⟩
  have l := (cyc r rfl edge h).1
  unfold Red at r f
  omega

theorem signedNesting (a : Middle M A lt x) (m : Middle M A lt y)
    (xy : M.L x y = b) (az : A z) (yz : Red (M.L y z)) : M.L x z = M.L y z := by
  obtain ⟨t,g,h,r⟩ := complete o k m az yz
  have xz := nested o k a m.1 (mixed o k m) xy az yz
  have xt := nested o k a m.1 (mixed o k m) xy g h
  have j := (cyc xz rfl xt r).2
  exact j.symm.trans (cyc yz rfl h r).2

end RACatalog.S0N2.RA79.IndependentCut.OrderPair
