/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import Solution.Theory.RA79.Separator
public import Mathlib.Order.Filter.Basic

/-!
# Returning from a high point to a low point in 79₈₃

For any finite test set, choose a low and a high point joined by a red
edge and return from high to low along two blue edges. The two blue sides
of the intermediate point give blocks on the test set. The limit argument
in `Recurrence` uses `limitBlock` to obtain blocks on the entire base.
-/

@[expose] public section

namespace RACatalog.S0N2.RA79

open Cslib.RelationAlgebra Filter

variable {X : Type*} (M : code.Rep X) {a b : ℕ}

theorem bracket (ra : Red a) (blue : b = 3 ∨ b = 4) {x y : X} (ne : x ≠ y) :
    ∃ z, M.L x z = a ∧ M.L y z = b := by
  have nz := mt (M.eq_zero_iff x y).mp ne
  have valid : ∀ i j k : Fin 5, (i.val = 1 ∨ i.val = 2) → (j.val = 3 ∨ j.val = 4) →
      k.val ≠ 0 → code.cyc i (code.conv j) k = true := by decide +kernel
  have al : a < code.k := by unfold Red at ra; change a < 5; omega
  have bl : b < code.k := by change b < 5; omega
  obtain ⟨z,xz,zy⟩ := M.wit x y a (code.conv b) al (sound.lawful.conv_lt bl)
    (valid ⟨_,al⟩ ⟨_,bl⟩ ⟨_,M.lt x y⟩ ra blue nz)
  exact ⟨z,xz,by rw [M.L_conv sound.lawful z y,zy,sound.lawful.conv_conv bl]⟩

/-- Two points in the same signed red neighbourhood cannot be red-adjacent. -/
theorem comparable {x y z : X} (ra : Red a) (xy : M.L x y = a) (xz : M.L x z = a) :
    ¬ Red (M.L y z) := by
  have eq : M.L y x = M.L z x := by rw [M.L_conv sound.lawful x y,
    M.L_conv sound.lawful x z,xy,xz]
  exact sameRed M (reverseRed M (xy.symm ▸ ra)) eq

/-- Every signed red neighbourhood has points arbitrarily high or low
relative to any prescribed finite set, allowing red contacts. -/
theorem extreme (ra : Red a) (blue : b = 3 ∨ b = 4) (x : X) (F : Finset X) :
    ∃ z, M.L x z = a ∧ ∀ y ∈ F, Red (M.L y z) ∨ M.L y z = b := by
  classical
  -- Keep a blue intermediate point for each old comparison, so a later
  -- choice of z preserves it by transitivity on the signed neighbourhood.
  suffices ∃ z, M.L x z = a ∧ ∀ y ∈ F, x = y ∨
      ∃ t, M.L x t = a ∧ M.L y t = b ∧ M.L t z = b by
    obtain ⟨z,xz,h⟩ := this
    refine ⟨z,xz,fun y hy ↦ ?_⟩
    rcases h y hy with rfl | ⟨t,_,yt,tz⟩
    · exact .inl (xz.symm ▸ ra)
    · exact or_iff_not_imp_left.mpr (step M blue yt tz)
  induction F using Finset.induction_on with
  | empty =>
    have al : a < code.k := by unfold Red at ra; change a < 5; omega
    obtain ⟨z,xz,_⟩ := M.wit x x a (code.conv a) al (sound.lawful.conv_lt al)
      (by rw [M.L_self]; exact sound.lawful.cyc_conv_self al)
    exact ⟨z,xz,by simp⟩
  | @insert y F _ ih =>
    obtain ⟨z,xz,prev⟩ := ih
    by_cases eq : x = y
    · exact ⟨z,xz,by simpa [eq] using prev⟩
    obtain ⟨t,xt,yt⟩ := bracket M ra blue eq
    by_cases tz : M.L t z = b
    · exact ⟨z,xz,by simp only [Finset.forall_mem_insert]; exact ⟨.inr ⟨t,xt,yt,tz⟩,prev⟩⟩
    have ne : x ≠ t := by
      rintro rfl
      rw [M.L_self] at xt
      unfold Red at ra
      omega
    obtain ⟨u,xu,tu⟩ := bracket M ra blue ne
    have zu : M.L z u = b := by
      have nr := comparable M ra xt xz
      have bound := M.lt t z
      change M.L t z < 5 at bound
      unfold Red at nr
      have cases' : M.L t z = 0 ∨ M.L t z = 7 - b := by omega
      rcases cases' with e | e
      · rwa [← (M.eq_zero_iff _ _).mp e]
      have zt : M.L z t = b := by
        rw [M.L_conv sound.lawful t z,e]
        rcases blue with rfl | rfl <;> decide
      exact step M blue zt tu (comparable M ra xz xu)
    refine ⟨u,xu,?_⟩
    rw [Finset.forall_mem_insert]
    refine ⟨.inr ⟨t,xt,yt,tu⟩,fun v hv ↦ ?_⟩
    rcases prev v hv with e | ⟨w,xw,vw,wz⟩
    · exact .inl e
    · exact .inr ⟨w,xw,vw,step M blue wz zu (comparable M ra xw xu)⟩

variable {L H W : X → Prop}

/-- Even a finite separator with internal red edges cannot separate two blocks. -/
theorem infiniteSeparator [Nonempty X] (cover : ∀ x, L x ∨ H x ∨ W x)
    (low : Block M L) (high : Block M H) (sep : ∀ x y, H x → L y → M.L x y ≠ 3) :
    Set.Infinite {x | W x} := by
  classical
  intro fin
  have noL (x : X) (l : L x) : False := by
    obtain ⟨a,ra,absent⟩ := low x l
    obtain ⟨z,xz,top⟩ := extreme M ra (Or.inl rfl) x fin.toFinset
    have hz : H z := by
      rcases cover z with p | p | p
      · exact (absent z p xz).elim
      · exact p
      · have e := top z (fin.mem_toFinset.mpr p)
        rw [M.L_self] at e
        unfold Red at e
        omega
    obtain ⟨u,zu,ux⟩ := middle M (Or.inl rfl) (reverseRed M (xz.symm ▸ ra))
    have wu : W u := by
      rcases cover u with p | p | p
      · exact (sep z u hz p zu).elim
      · exact (sep u x p l ux).elim
      · exact p
    have e := top u (fin.mem_toFinset.mpr wu)
    rw [flip M (Or.inl rfl) zu] at e
    unfold Red at e
    omega
  obtain ⟨x⟩ := ‹Nonempty X›
  obtain ⟨y,_,outside⟩ := extreme M (Or.inl rfl) (Or.inl rfl) x fin.toFinset
  have h : H y := by
    rcases cover y with l | h | w
    · exact (noL y l).elim
    · exact h
    · have e := outside y (fin.mem_toFinset.mpr w)
      rw [M.L_self] at e
      unfold Red at e
      omega
  obtain ⟨a,ra,absent⟩ := high y h
  obtain ⟨z,yz,out⟩ := extreme M ra (Or.inl rfl) y fin.toFinset
  rcases cover z with l | h | w
  · exact noL z l
  · exact absent z h yz
  · have e := out z (fin.mem_toFinset.mpr w)
    rw [M.L_self] at e
    unfold Red at e
    omega

/-- A red edge from a low point to a high point, with a blue path back.
The two bounds on F allow red exceptions. -/
structure Return (F : Finset X) (l h w : X) : Prop where
  edge : Red (M.L l h)
  up : M.L h w = 3
  down : M.L w l = 3
  low : ∀ x ∈ F, Red (M.L x l) ∨ M.L x l = 4
  high : ∀ x ∈ F, Red (M.L x h) ∨ M.L x h = 3

/-- Both red directions can be prescribed independently. -/
theorem returns (x : X) (ra : Red a) (rb : Red b) (F : Finset X) :
    ∃ l h w, Return M F l h w ∧ M.L x l = a ∧ M.L l h = b := by
  obtain ⟨l,xl,lo⟩ := extreme M ra (Or.inr rfl) x F
  obtain ⟨h,lh,hi⟩ := extreme M rb (Or.inl rfl) l F
  have r : Red (M.L l h) := lh.symm ▸ rb
  obtain ⟨w,hw,wl⟩ := middle M (Or.inl rfl) (reverseRed M r)
  exact ⟨l,h,w,⟨r,hw,wl,lo,hi⟩,xl,lh⟩

/-- A red triangle is necessarily cyclic. -/
theorem redTriangle {x y z : X} (xy : M.L x y = 1)
    (xz : Red (M.L x z)) (yz : Red (M.L y z)) :
    M.L y z = 1 ∧ M.L z x = 1 := by
  have t := M.cyc x z y
  rw [M.L_conv sound.lawful x z]
  rcases xz with e | e <;> rcases yz with f | f <;>
    rw [e,f,xy] at t <;> first | contradiction | rw [e,f]; exact ⟨rfl,rfl⟩

/-- A set eventually covered by red neighbourhoods is a block. -/
theorem limitBlock {P : X → Prop} {ι : Type*} {f : Filter ι} [f.NeBot]
    (p : ι → X) (touch : ∀ x, P x → ∀ᶠ i in f, Red (M.L x (p i))) : Block M P := by
  intro x hx
  by_cases h : ∀ y, P y → M.L x y ≠ 1
  · exact ⟨1,Or.inl rfl,h⟩
  push Not at h
  obtain ⟨y,hy,xy⟩ := h
  refine ⟨2,Or.inr rfl,fun z hz xz ↦ ?_⟩
  obtain ⟨i,rx,ry,rz⟩ := ((touch x hx).and ((touch y hy).and (touch z hz))).exists
  have zx : M.L z x = 1 := by rw [M.L_conv sound.lawful x z,xz]; decide
  have u := (redTriangle M xy rx ry).2
  have v := (redTriangle M zx rz rx).1
  rw [M.L_conv sound.lawful x (p i),v] at u
  contradiction

end RACatalog.S0N2.RA79
