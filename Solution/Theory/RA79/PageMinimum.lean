/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Solution.Theory.RA79.TwoPages

/-! # No two pages cover one signed neighbourhood -/

@[expose] public section
namespace RACatalog.S0N2.RA79.PageCover
open Deletion
variable {X : Type*} {M : code.Rep X} {d : ℕ} {x u v s t z y : X}
  (r : Red d) (uv : M.L u v = d) (st : M.L s t = d)
  (cover : ∀ z, M.L x z = d → OnPage M d u v z ∨ OnPage M d s t z)

include r in
theorem commonTarget (n : ¬ Red (M.L u s)) : ∃ y, M.L u y = d ∧ M.L s y = d := by
  by_cases eq : u = s
  · subst s
    obtain ⟨y,uy,_⟩ := extreme M r (.inl rfl) u ∅
    exact ⟨y,uy,uy⟩
  exact both r r eq n

include r cover

/-- Any common target of the two tails must equal the centre. -/
theorem tailTarget (uy : M.L u y = d) (sy : M.L s y = d) : x = y := by
  by_contra n
  have miss : M.L x y ≠ d := by
    intro e
    cases cover _ e with
    | inl h => have := rev r h.2; unfold Red at r; omega
    | inr h => have := rev r h.2; unfold Red at r; omega
  obtain ⟨z,xz,zy⟩ := redPath M r n miss
  rcases cover _ xz with a|a
  · exact sameRed M (uy.symm ▸ r) (uy.trans zy.symm) (reverseRed M (a.2.symm ▸ r))
  exact sameRed M (sy.symm ▸ r) (sy.trans zy.symm) (reverseRed M (a.2.symm ▸ r))


/-- Nonred tails would both point to the centre. A red path between
them then supplies another target missed by the whole neighbourhood. -/
theorem tailsRed : Red (M.L u s) := by
  by_contra nr
  obtain ⟨y,uy,sy⟩ := commonTarget r nr
  have e := tailTarget r cover uy sy
  subst y
  have ne : u ≠ s := by
    rintro rfl
    have diff : x ≠ u := by rintro rfl; rw [M.L_self] at uy; unfold Red at r; omega
    obtain ⟨z,xz,uz⟩ := bracket M r (.inl rfl) diff
    have zu := (cover z xz).elim (fun h ↦ h.2) (fun h ↦ h.2)
    exact rb (rr r) (.inl rfl) ((rev r zu).symm.trans uz)
  obtain ⟨w,uw,ws⟩ := redPath M r ne (fun e ↦ nr (e.symm ▸ r))
  have xw : x ≠ w := by
    rintro rfl
    have := rev r ws
    unfold Red at r
    omega
  obtain ⟨z,xz,zw⟩ := redPath M r xw (fun h ↦ comparable M r uy uw (h.symm ▸ r))
  rcases cover _ xz with a|a
  · exact sameRed M (zw.symm ▸ r) (zw.trans uw.symm) (a.2.symm ▸ r)
  exact sameRed M (a.2.symm ▸ r) (a.2.trans ws.symm) (zw.symm ▸ r)

include uv st

/-- Neither tail can send an arrow to the other. -/
theorem tailMiss : M.L u s ≠ d := by
  intro us
  obtain ⟨p,xp,n⟩ := missPage r st x
  obtain ⟨xv,xu⟩ := OnPage.avoids r ((cover p xp).resolve_right n) xp
  have diff : x ≠ u := fun e ↦ xv (e.symm ▸ (show Red (M.L u v) from uv.symm ▸ r))
  have ux : M.L u x = d := by
    have h : Red (M.L x u) := by
      by_contra no
      obtain ⟨z,xz,uz⟩ := both r r diff no
      rcases cover _ xz with a|a
      · have := rev r a.2
        unfold Red at r
        omega
      exact comparable M r uz us (a.2.symm ▸ r)
    have := rev h rfl
    unfold Red at r h
    omega
  have xt : x ≠ t := fun e ↦ comparable M r us ux (e.symm ▸ (show Red (M.L s t) from st.symm ▸ r))
  obtain ⟨q,xq,m⟩ := missPage r uv x
  have non := (OnPage.avoids r ((cover q xq).resolve_left m) xq).1
  obtain ⟨z,xz,zt⟩ := redPath M r xt (fun e ↦ non (e.symm ▸ r))
  have zu := ((cover _ xz).resolve_right fun a ↦ by
    have := rev r a.1; unfold Red at r; omega).2
  obtain ⟨y,uy,ty⟩ := commonTarget r (comparable M r zu zt)
  have ne : x ≠ y := fun e ↦ non (reverseRed M (show Red (M.L t x) from e.symm ▸ (ty.symm ▸ r)))
  obtain ⟨w,xw,wy⟩ := redPath M r ne (fun h ↦ comparable M r ux uy (h.symm ▸ r))
  rcases cover _ xw with a|a
  · exact sameRed M (wy.symm ▸ r) (wy.trans uy.symm) (a.2.symm ▸ r)
  exact comparable M r a.1 ty (wy.symm ▸ r)

theorem noTwo : False := by
  have h := tailsRed r cover
  have a := tailMiss r uv st cover
  have c := tailMiss r st uv (fun z e ↦ (cover z e).symm)
  have := rev h rfl
  unfold Red at r h
  omega

end RACatalog.S0N2.RA79.PageCover
