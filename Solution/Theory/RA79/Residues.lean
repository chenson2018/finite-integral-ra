/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import Solution.Theory.RA79.Cosets
public import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.Tactic.Abel

/-!
# Passing to the quotient by an independent blue side in 79₈₃
-/

@[expose] public section

namespace RACatalog.S0N2.RA79.Recurrent

variable {X Y : Type*} [AddCommGroup X] [AddCommGroup Y] {M : code.Rep X}

/-- Coordinates in the quotient, with origin on H. -/
structure Coordinates (P : Recurrent M) (Y : Type*) [AddCommGroup Y] where
  q : X → Y
  onto : Function.Surjective q
  affine : ∀ x y z, q (x + (y - z)) = q x + (q y - q z)
  zero : ∀ x, q x = 0 ↔ P.H x

theorem coordinates (P : Recurrent M) (tr : TranslationInvariant M) (ind : Independent M P.H) :
    ∃ (K : AddSubgroup X), Nonempty (Coordinates P (X ⧸ K)) := by
  obtain ⟨_,o,_,ho,_⟩ := P.extremes ∅
  let K := AddSubgroup.ofSub {x | P.H (o+x)} ⟨0,by simpa using ho⟩
    (fun x hx y hy ↦ by
      change P.H (o + (x + -y))
      rw [show o + (x + -y) = o + ((o+x) - (o+y)) by abel]
      exact P.coset tr ind _ _ _ ho hx hy)
  let f := QuotientAddGroup.mk' K
  refine ⟨K,⟨fun x ↦ f (x-o),?_,?_,?_⟩⟩
  · intro y
    obtain ⟨x,rfl⟩ := QuotientAddGroup.mk'_surjective K y
    exact ⟨x+o,by simp [f]⟩
  · intro x y z
    simp only [map_sub,map_add]
    abel
  · intro x
    rw [show f (x-o) = 0 ↔ x-o ∈ K from QuotientAddGroup.eq_zero_iff _]
    change P.H (o+(x-o)) ↔ P.H x
    rw [add_sub_cancel]

namespace Coordinates

variable {P : Recurrent M} (C : Coordinates P Y) (tr : TranslationInvariant M)
  (ind : Independent M P.H)

theorem notLow {x} (lx : P.L x) : C.q x ≠ 0 := by
  intro e
  have h := (P.highEq x).mp ((C.zero x).mp e)
  have := (P.lowEq x).mp lx
  omega

theorem notWall {x} (wx : P.W x) : C.q x ≠ 0 := by
  intro e
  have h := (P.highEq x).mp ((C.zero x).mp e)
  have := (P.wallEq x).mp wx
  omega

include tr

theorem transfer {x y z w} (eq : C.q y - C.q x = C.q w - C.q z)
    (lab : ℕ) (e : M.L x y = lab) :
    ∃ t, C.q t = C.q w ∧ M.L z t = lab := by
  refine ⟨z+(y-x),by rw [C.affine,eq,add_sub_cancel],?_⟩
  rw [← tr _ _ (x-z),show z+(x-z) = x by abel,show z+(y-x)+(x-z) = y by abel,e]

theorem redLow {l} (ll : P.L l) : ∃ h u, C.q h = 0 ∧ C.q u = C.q l ∧ Red (M.L h u) := by
  classical
  obtain ⟨_,h,_,hh,_⟩ := P.extremes ∅
  obtain ⟨t,e,hi⟩ := P.repeats.extremeShift tr {l,h} {h} (.inl rfl)
  have zh := (C.zero h).mpr hh
  have zt := (C.zero (h+t)).mpr ((P.highEq _).mpr
    ((e h (by simp)).trans ((P.highEq _).mp hh)))
  have lt := (P.lowEq _).mpr ((e l (by simp)).trans ((P.lowEq _).mp ll))
  refine ⟨h,l+t,zh,?_,(hi l (by simp) h (by simp)).resolve_right (P.cut _ _ hh lt)⟩
  rw [show l+t = l+((h+t)-h) by abel,C.affine,zt,zh,sub_zero,add_zero]

include ind

theorem proper {x y} (xy : Red (M.L x y)) : C.q x ≠ C.q y := by
  intro e
  obtain ⟨_,h,_,hh,_⟩ := P.extremes ∅
  obtain ⟨t,eq,lab⟩ := C.transfer tr (x := x) (y := y) (z := h) (w := h) (by simp [e]) _ rfl
  exact ind h t hh ((C.zero _).mp (eq.trans ((C.zero _).mpr hh))) (lab.symm ▸ xy)

theorem fourth (a b : Y) : ∃ x, C.q x ≠ 0 ∧ C.q x ≠ a ∧ C.q x ≠ b := by
  classical
  by_contra! no
  let k (x) : Fin 3 := if C.q x = 0 then 0 else if C.q x = a then 1 else 2
  apply noProperThree M k
  intro x y xy e
  apply C.proper tr ind xy
  have hx := no x
  have hy := no y
  unfold k at e
  split_ifs at e <;> first | contradiction | grind

/-- If one sign accounts for every high move, the low moves must use the
other sign. Otherwise the three residues 0, a and -a form a subgroup,
and an entire translate of a red edge lies in the other wing. -/
private theorem single {a : Y} {d : ℕ} (rd : Red d)
    (side : ∀ l, P.L l → C.q l = -a) (part : ∀ x, P.Wing d x → C.q x = a) :
    ∀ x y, P.Wing (3-d) x → P.Wing (3-d) y → C.q x = C.q y := by
  obtain ⟨l,h,ll,hh,_⟩ := P.extremes ∅
  have hl := side l ll
  have zero := (C.zero _).mpr hh
  obtain ⟨e,re,act⟩ := P.moveLow tr ll hh
  have val (x) (wx : P.Wing e x) : C.q x + a = -a := by
    have r := side _ (act x wx)
    rwa [C.affine,zero,hl,zero_sub,neg_neg] at r
  by_cases eq : e = d
  · subst e
    obtain ⟨w,_,ww,_⟩ := P.tips rd
    have rel := val w ww
    rw [part w ww] at rel
    obtain ⟨x,x0,xa,xn⟩ := C.fourth tr ind a (-a)
    obtain ⟨u,v,hu,hv,r⟩ := C.redLow tr ll
    let y := x + (v-u)
    have qy : C.q y = C.q x - a := by
      unfold y
      rw [C.affine,hu,hv,hl,sub_zero,sub_eq_add_neg]
    have step : Red (M.L x y) := by
      unfold y
      rw [← tr _ _ (u-x),show x+(u-x) = u by abel,show x+(v-u)+(u-x) = v by abel]
      exact r
    have wing (z) (nz : C.q z ≠ 0) (na : C.q z ≠ a) (nn : C.q z ≠ -a) :
        P.Wing (3-d) z := by
      have wz := ((P.cover z).resolve_left (fun lz ↦ nn (side z lz))).resolve_left
        (fun hz ↦ nz ((C.zero _).mpr hz))
      obtain ⟨b,rb,wb⟩ := P.wing wz
      have bd : b ≠ d := fun e ↦ na (part z (e ▸ wb))
      exact (show b = 3-d by unfold Red at *; omega) ▸ wb
    have wy : P.Wing (3-d) y := by
      apply wing
      · rwa [qy,ne_eq,sub_eq_zero]
      · rw [qy,ne_eq,sub_eq_iff_eq_add,rel]
        exact xn
      · rw [qy,ne_eq,sub_eq_iff_eq_add,neg_add_cancel]
        exact x0
    exact (P.wingIndependent (show Red (3-d) by unfold Red at *; omega)
      _ _ (wing _ x0 xa xn) wy step).elim
  rw [← show e = 3-d by unfold Red at *; omega]
  exact fun x y wx wy ↦ add_right_cancel ((val x wx).trans (val y wy).symm)

theorem wingValue {d} (rd : Red d) :
    ∀ x y, P.Wing d x → P.Wing d y → C.q x = C.q y := by
  obtain ⟨_,h,_,hh,_⟩ := P.extremes ∅
  have high (l) (ll : P.L l) : ∃ e, Red e ∧ ∀ x, P.Wing e x → C.q x = -C.q l := by
    obtain ⟨e,re,act⟩ := P.moveHigh tr ll hh
    refine ⟨e,re,fun x wx ↦ ?_⟩
    have a := (C.zero _).mpr (act x wx)
    rw [C.affine,(C.zero _).mpr hh,sub_zero] at a
    exact eq_neg_of_add_eq_zero_left a
  by_cases hit : ∃ l, P.L l ∧ ∀ x, P.Wing d x → C.q x = -C.q l
  · obtain ⟨l,_,eq⟩ := hit
    exact fun x y wx wy ↦ (eq x wx).trans (eq y wy).symm
  have other : Red (3-d) := by unfold Red at *; omega
  have all (l) (ll : P.L l) : ∀ x, P.Wing (3-d) x → C.q x = -C.q l := by
    obtain ⟨e,re,val⟩ := high l ll
    have ne : e ≠ d := fun eq ↦ hit ⟨l,ll,eq ▸ val⟩
    rwa [← show e = 3-d by unfold Red at *; omega]
  obtain ⟨w,_,ww,_⟩ := P.tips other
  obtain ⟨l,_,ll,_⟩ := P.extremes ∅
  have side (z) (lz : P.L z) : C.q z = -C.q w := by rw [all z lz w ww,neg_neg]
  have part (x) (wx : P.Wing (3-d) x) : C.q x = C.q w :=
    (all l ll x wx).trans (all l ll w ww).symm
  simpa only [show 3-(3-d) = d by unfold Red at *; omega] using C.single tr ind other side part

end Coordinates

end RACatalog.S0N2.RA79.Recurrent
