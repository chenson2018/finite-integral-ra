/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import Solution.Theory.RA79.Cyclic
public import Solution.Theory.RA79.Arrows
import Mathlib.Tactic.Abel

/-!
# No translation-invariant abelian representation of 79₈₃

The last two cases only require small witness configurations. We write
a for the first wall residue, b = a+a for the second and d for the red
sign missing in the first part of the wall.
-/

@[expose] public section

namespace RACatalog.S0N2.RA79

variable {X Y : Type*} [AddCommGroup X] [AddCommGroup Y] {M : code.Rep X}
  {P : Recurrent M}

namespace Recurrent.Chart

variable {C : Coordinates P Y} {a b : Y} {d : ℕ} (T : Chart C a b d)
  (tr : TranslationInvariant M) (ind : Independent M P.H)
  (na : -a ≠ a) (nb : -a ≠ b) (dbl : a + a = b)

include T tr na nb

private theorem noBlue {x y} (eq : C.q y - C.q x = -a) : M.L x y ≠ 3 := by
  intro e
  obtain ⟨_,h,_,hh,_⟩ := P.extremes ∅
  let z := h + (y-x)
  have qz : C.q z = -a := by
    unfold z
    rw [C.affine,eq,(C.zero _).mpr hh,zero_add]
  have lz : P.L z := by
    rcases P.cover z with l | high | w
    · exact l
    · exact (T.nonzero (neg_eq_zero.mp (qz.symm.trans ((C.zero _).mpr high)))).elim
    · exact ((T.wall _ w).elim (fun u ↦ na (qz.symm.trans u))
        (fun u ↦ nb (qz.symm.trans u))).elim
  apply P.cut h z hh lz
  unfold z
  rw [← tr _ _ (x-h),show h+(x-h) = x by abel,show h+(y-x)+(x-h) = y by abel,e]

include dbl

private theorem noRed {x y} (eq : C.q y - C.q x = a) : M.L x y ≠ d := by
  intro e
  obtain ⟨w,_,wing,_⟩ := P.tips T.swap.sign
  have qw := T.second _ wing
  let z := w + (x-y)
  have qz : C.q z = a := by
    unfold z
    rw [C.affine,qw,← neg_sub,eq,← dbl,add_neg_cancel_right]
  have wz : P.Wing d z := by
    have wall : P.W z := by
      rcases P.cover z with l | h | v
      · rcases T.low _ l with k | k
        · exact (na (k.symm.trans qz)).elim
        · exact (nb (by rw [← qz,k,neg_neg])).elim
      · exact (T.nonzero (qz.symm.trans ((C.zero _).mpr h))).elim
      · exact v
    obtain ⟨n,rn,wn⟩ := P.wing wall
    by_cases ed : n = d
    · exact ed ▸ wn
    have rd := T.sign
    have other : n = 3-d := by unfold Red at *; omega
    exact (T.diff (qz.symm.trans (T.second _ (other ▸ wn)))).elim
  apply wz.2 _ wing.1
  unfold z
  rw [← tr _ _ (y-w),show w+(x-y)+(y-w) = x by abel,show w+(y-w) = y by abel,e]

include ind

private theorem fourImpossible (same : -b = b) : False := by
  let A (v : Y) (x : X) := C.q x = v
  have independent (v) : Independent M (A v) :=
    fun _ _ e f r ↦ C.proper tr ind r (e.trans f.symm)
  apply noPairing M ∅ _ (independent 0) (independent a) (independent b) (independent (-a))
    T.sign T.sign
  · intro x y hx hy
    exact T.noRed tr na nb dbl (by rw [hx,hy,sub_zero])
  · intro x y hx hy
    apply T.noRed tr na nb dbl
    rw [hx,hy,sub_eq_add_neg,same,← dbl,neg_add_cancel_left]
  · intro x _
    unfold A
    rcases T.all (C.q x) with h | h | h | h | h <;> simp [h,same]

private theorem fiveImpossible (diff : -b ≠ b) : False := by
  classical
  have ba : -b ≠ a := fun e ↦ nb (by rw [← e,neg_neg])
  have bb : b+b = -a := by
    apply (T.swap.twice diff ba).resolve_left
    intro eq
    apply nb
    have rel : (a+a)+b = a := dbl ▸ eq
    exact (eq_neg_of_add_eq_zero_left (show b+a = 0 by
      apply add_left_cancel (a := a)
      rw [add_zero,add_comm b a,← add_assoc,rel])).symm
  obtain ⟨_,x,_,hx,_⟩ := P.extremes ∅
  obtain ⟨t,e,hi⟩ := P.repeats.extremeShift tr {x} {x} (.inl rfl)
  let y := x+t
  have hy : P.H y := (P.highEq _).mpr
    ((e x (by simp)).trans ((P.highEq _).mp hx))
  have eq : C.q x = C.q y := ((C.zero _).mpr hx).trans ((C.zero _).mpr hy).symm
  have ne : x ≠ y := by
    intro v
    have r : Red (M.L x y) ∨ M.L x y = 3 := hi x (by simp) x (by simp)
    rw [← v,M.L_self] at r
    unfold Red at r
    omega
  exact noPentagon M C.q bb T.all (fun r ↦ C.proper tr ind r) T.sign (.inl rfl)
    (T.noRed tr na nb dbl) (T.noBlue tr na nb) (T.swap.noBlue tr diff ba) ne eq

end Recurrent.Chart

/-- No abelian group can act on itself by translations preserving
all the labels of a representation of 79₈₃. -/
theorem noAbelian (tr : TranslationInvariant M) : False := by
  obtain ⟨P,ind⟩ := recurrentUpper tr
  obtain ⟨K,⟨C⟩⟩ := P.coordinates tr ind
  obtain ⟨_,_,S⟩ := C.chart tr ind
  obtain ⟨a,b,d,T,na,nb,dbl⟩ := S.orient tr ind
  by_cases same : -b = b
  · exact T.fourImpossible tr ind na nb dbl same
  · exact T.fiveImpossible tr ind na nb dbl same

open Cslib.RelationAlgebra in
theorem catalogNoAbelian {N : AtomicNetwork ra79 X} (sat : N.Saturated) :
    ¬ TranslationInvariant (sound.repOfNetwork sat) :=
  fun tr ↦ noAbelian tr

end RACatalog.S0N2.RA79
