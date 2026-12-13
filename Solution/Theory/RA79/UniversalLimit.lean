/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import Solution.Theory.RA79.UniversalSigns

/-!
# No universal point in a frame of 79₈₃

Take the limit frame Q of the wall neighbours of u and a neighbour i
whose sign towards u is the limiting sign from u. A triangle completion
gives a wall neighbour y of i in the upper class of Q. A second wall
neighbour w of i lies above y and u, hence below some wall neighbour
k of u. A sufficiently late realization t of the limit lies above k and
has the opposite sign to i towards u. Thus t cannot be red to either
w or y. The path y < w < k < t now contradicts the cut of Q.
-/

@[expose] public section

namespace RACatalog.S0N2.RA79.Frame

variable {X : Type*} {M : code.Rep X} (P : Frame M)

theorem noUniversal (u : X) : ¬ P.Universal u := by
  classical
  intro hu
  obtain ⟨Q,wu,inc,_,hit⟩ := P.universalFrame hu
  have r := Q.fw _ wu
  obtain ⟨i,ui,wi,_⟩ := P.lowWallAtUniversal hu
    (show Red (3-Q.f u) by unfold Red at *; omega) ∅
  have iu : M.L i u = Q.f u := by
    rw [M.L_conv sound.lawful u i,ui]
    rcases r with a|a <;> rw [a] <;> rfl
  have ri : Red (M.L i u) := iu.symm ▸ r
  have a := reverseRed M ri
  have ne : i ≠ u := by rintro rfl; rw [M.L_self] at ri; unfold Red at ri; omega
  have diff : M.L i u ≠ M.L u i := by unfold Red at *; omega
  obtain ⟨z,iz,zu⟩ := redPath M a ne diff
  have nz : i ≠ z := by rintro rfl; rw [M.L_self] at iz; unfold Red at a; omega
  obtain ⟨y,iy,zy⟩ := bracket M ri (.inl rfl) nz
  obtain ⟨qy,wy,_⟩ := P.universalTriangleAbove hu Q inc hit ⟨wi,ri⟩ iu iz zu iy zy
  obtain ⟨w,iw,ww,uw,top⟩ := P.highWallAtUniversal hu ri {y}
  have yw := (top y (by simp)).resolve_left (comparable M ri iy iw)
  obtain ⟨k,hk,wk⟩ := P.universalWallAbove hu ww uw
  obtain ⟨t,ht,e⟩ := hit {u,k}
  have kt := (e k (by simp)).trans (inc _ hk)
  have tu : M.L t u = M.L u i := by
    rw [M.L_conv sound.lawful u t,e u (by simp),← iu,← M.L_conv sound.lawful i u]
  have avoid (v) (wv : P.W v) (iv : M.L i v = M.L i u) : ¬ Red (M.L v t) := by
    intro vt
    have tv := (P.universalSign ht.1 hu ht.2 wv (reverseRed M vt)).trans tu
    have vi := reverseRed M (iv.symm ▸ ri : Red (M.L i v))
    obtain ⟨d,rd,no⟩ := P.wall v wv
    have := no i wi
    have := no t ht.1
    have eq : M.L v i = M.L v t := by unfold Red at *; omega
    apply diff
    rw [← iv,M.L_conv sound.lawful v i,eq,← M.L_conv sound.lawful v t,tv]
  have wt := step M (.inl rfl) wk kt (avoid _ ww iw)
  exact Q.forward.cut _ _ qy (inc _ ht) (step M (.inl rfl) yw wt (avoid _ wy iy))

/-- Each lower point has an upper point strictly above it. -/
theorem upperAbove {l} (hl : P.forward.L l) :
    ∃ h, P.forward.H h ∧ M.L l h = 3 := by
  have n : ¬ ∀ h, P.forward.H h → Red (M.L l h) :=
    fun a ↦ P.noUniversal l ⟨hl,a⟩
  push Not at n
  obtain ⟨h,hh,nr⟩ := n
  refine ⟨h,hh,?_⟩
  have nz : M.L l h ≠ 0 := by
    intro e
    change P.f l = 3 at hl
    change P.f h = 4 at hh
    rw [(M.eq_zero_iff _ _).mp e,hh] at hl
    contradiction
  have n4 : M.L l h ≠ 4 := fun e ↦ P.forward.cut h l hh hl (flip M (.inr rfl) e)
  have b : M.L l h < 5 := M.lt _ _
  unfold Red at nr
  omega

/-- Each upper point has a lower point strictly below it. -/
theorem lowerBelow {h} (hh : P.forward.H h) :
    ∃ l, P.forward.L l ∧ M.L l h = 3 := by
  obtain ⟨l,hl,e⟩ := (BlueDual.reflect P).upperAbove ((BlueDual.low P _).mpr hh)
  change BlueDual.swap (P.f l) = 4 at hl
  refine ⟨l,(BlueDual.invol _).symm.trans (congrArg BlueDual.swap hl),?_⟩
  exact flip M (.inr rfl) ((BlueDual.invol _).symm.trans (congrArg BlueDual.swap e))

end RACatalog.S0N2.RA79.Frame
