/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import Solution.Theory.RA79.Chromatic
import Mathlib.Order.Filter.Ultrafilter.Basic
import Mathlib.Order.Filter.AtTopBot.Finset

/-!
# Blue pasts and futures in 79₈₃

For either blue orientation and any root x, the points above x can
be covered by two blocks. These have common red neighbours in prescribed
positions relative to x. Each point above x has neighbours of both red
signs above x. In particular a single block never suffices.
-/

@[expose] public section

namespace RACatalog.S0N2.RA79

open Cslib.RelationAlgebra Filter

variable {X : Type*} (M : code.Rep X) {a b : ℕ} (blue : b = 3 ∨ b = 4)

/-- A proper red colouring on the indicated subset. -/
def ColoursOn (P : X → Prop) (n : ℕ) :=
  ∃ k : X → Fin n, ∀ x y, P x → P y → Red (M.L x y) → k x ≠ k y

include blue in
/-- Every finite part of the blue future has a cover by two red
neighbourhoods. The first centre h can be chosen arbitrarily high
in the indicated signed neighbourhood, and the second lies below x. -/
theorem coverAbove (x : X) (ra : Red a) (F : Finset X) :
    ∃ h w, M.L x h = a ∧ Extreme M F b h ∧ M.L h w = b ∧ M.L w x = b ∧
      ∀ y ∈ F, M.L x y = b → Red (M.L y h) ∨ Red (M.L y w) := by
  obtain ⟨h,xh,hi⟩ := extreme M ra blue x F
  obtain ⟨w,hw,wx⟩ := middle M blue (reverseRed M (x := x) (y := h) (xh.symm ▸ ra))
  exact ⟨h,w,xh,hi,hw,wx,fun y fy xy ↦ or_iff_not_imp_left.mpr fun n ↦
    diagonal M blue ((hi y fy).resolve_left n) hw wx xy⟩

include blue in
/-- The two blocks and the indicated positions of their common neighbours
can be fixed simultaneously on the entire blue future. -/
theorem twoAbove (x : X) (ra : Red a) :
    ∃ A B : X → Prop, Block M A ∧ Block M B ∧
      (∀ y, M.L x y = b → A y ∨ B y) ∧
      ∀ F : Finset X, ∃ h w, M.L x h = a ∧ Extreme M F b h ∧
        M.L h w = b ∧ M.L w x = b ∧
        ∀ y ∈ F, (Red (M.L y h) ↔ A y) ∧ (Red (M.L y w) ↔ B y) := by
  classical
  choose h w xh hi hw wx cov using coverAbove M blue x ra
  let U := Ultrafilter.of (atTop : Filter (Finset X))
  let f : Filter (Finset X) := U
  have : f.NeBot := inferInstanceAs (U : Filter (Finset X)).NeBot
  have large (F : Finset X) : ∀ᶠ D in f, F ⊆ D :=
    (eventually_ge_atTop F).filter_mono (Ultrafilter.of_le _)
  let P (p : Finset X → X) (y : X) := ∀ᶠ D in f, Red (M.L y (p D))
  have agree (p y) : ∀ᶠ D in f, Red (M.L y (p D)) ↔ P p y := by
    by_cases e : P p y
    · exact (show ∀ᶠ D in f, Red (M.L y (p D)) from e).mono fun _ r ↦ iff_of_true r e
    · have n : ∀ᶠ D in f, ¬ Red (M.L y (p D)) :=
        Ultrafilter.frequently_iff_eventually.mp (not_eventually.mp e)
      exact n.mono fun _ r ↦ iff_of_false r e
  have block (p) : Block M (P p) := limitBlock M (f := f) p fun _ a ↦ a
  refine ⟨P h,P w,block h,block w,fun y xy ↦ ?_,fun F ↦ ?_⟩
  · obtain ⟨D,s,e,g⟩ := ((large {y}).and ((agree h y).and (agree w y))).exists
    exact (cov D y (s (Finset.mem_singleton_self y)) xy).imp e.mp g.mp
  · have all : ∀ᶠ D in f, ∀ y ∈ F, (Red (M.L y (h D)) ↔ P h y) ∧
        (Red (M.L y (w D)) ↔ P w y) :=
      (eventually_all_finset F).mpr fun y _ ↦ (agree h y).and (agree w y)
    obtain ⟨D,s,e⟩ := ((large F).and all).exists
    exact ⟨_,_,xh D,fun y fy ↦ hi D y (s fy),hw D,wx D,e⟩

include blue in
theorem fourAbove (x : X) : ColoursOn M (fun y ↦ M.L x y = b) 4 := by
  classical
  obtain ⟨A,B,a,d,cov,_⟩ := twoAbove M blue x (.inl rfl)
  obtain ⟨u,hu⟩ := splitBlock M a
  obtain ⟨v,hv⟩ := splitBlock M d
  let k (y) : Fin 4 :=
    if A y then ⟨(u y).val,by omega⟩ else ⟨2+(v y).val,by omega⟩
  refine ⟨k,fun y z xy xz r e ↦ ?_⟩
  have eq := congrArg Fin.val e
  unfold k at eq
  split_ifs at eq with ay az az <;> simp only at eq
  · exact hu y z ay az r (by omega)
  · omega
  · omega
  · exact hv y z ((cov y xy).resolve_left ay) ((cov z xz).resolve_left az) r (by omega)

include blue in
theorem notBlockAbove (x : X) : ¬ Block M (fun y ↦ M.L x y = b) := by
  intro blk
  have lt : b < code.k := by change b < 5; omega
  obtain ⟨y,xy,_⟩ := M.wit x x b (code.conv b) lt (sound.lawful.conv_lt lt)
    (by rw [M.L_self]; exact sound.lawful.cyc_conv_self lt)
  obtain ⟨d,rd,miss⟩ := blk y xy
  have ne : y ≠ x := by rintro rfl; rw [M.L_self] at xy; omega
  obtain ⟨z,yz,xz⟩ := bracket M rd blue ne
  exact miss z xz yz

/-- A fixed finite sample forces four colours in every sufficiently
extreme blue future or past, if the whole graph needs six. -/
theorem fourAtExtremes (six : ExactPalette M 6) :
    ∃ F : Finset X, ∀ b, b = 3 ∨ b = 4 → ∀ x, Extreme M F (7-b) x →
      ∀ k : X → Fin 3, ∃ y ∈ F, ∃ z ∈ F,
        M.L x y = b ∧ M.L x z = b ∧ Red (M.L y z) ∧ k y = k z := by
  classical
  obtain ⟨F,test⟩ := six.2
  refine ⟨F,fun b d x e k ↦ ?_⟩
  obtain ⟨v,hv⟩ := splitBlock M (neighbourhood M x)
  let c (y) : Fin 5 :=
    if Red (M.L y x) then ⟨(v y).val,by omega⟩ else ⟨2+(k y).val,by omega⟩
  obtain ⟨y,fy,z,fz,r,eq⟩ := test c
  refine ⟨y,fy,z,fz,?_⟩
  have out (u) (fu : u ∈ F) (n : ¬ Red (M.L u x)) : M.L x u = b := by
    rw [flip M (show 7-b = 3 ∨ 7-b = 4 by omega) ((e u fu).resolve_left n)]
    omega
  have t := congrArg Fin.val eq
  unfold c at t
  split_ifs at t with ny nz nz <;> simp only at t
  · exact (hv y z ny nz r (by omega)).elim
  · omega
  · omega
  · exact ⟨out y fy ny,out z fz nz,r,by omega⟩

end RACatalog.S0N2.RA79
