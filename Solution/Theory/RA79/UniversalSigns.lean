/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import Solution.Theory.RA79.UniversalOrder

/-!
# Both signs occur cofinally among the wall neighbours of a universal point
-/

@[expose] public section

namespace RACatalog.S0N2.RA79.Frame

variable {X : Type*} {M : code.Rep X} (P : Frame M) {u : X}

theorem universalWallAbove (hu : P.Universal u) {w} (ww : P.W w)
    (uw : M.L u w = 3) : ∃ k, P.WallNeighbour u k ∧ M.L w k = 3 := by
  obtain ⟨d,rd,miss⟩ := P.wall w ww
  obtain ⟨l,wl,out,low⟩ := P.lowOutside w rd {u}
  have ll := (P.forward.cover l).resolve_right fun t ↦ miss l (t.resolve_left out) wl
  have lu := flip M (.inr rfl) ((low u (by simp)).resolve_left (P.universalIsolated hu ll))
  obtain ⟨k,wk,kl⟩ := middle M (.inl rfl) (wl.symm ▸ rd : Red (M.L w l))
  have ku := diagonal M (.inl rfl) kl lu uw wk
  exact ⟨k,⟨((P.forward.cover k).resolve_left fun a ↦
    P.universalIsolated hu a (reverseRed M ku)).resolve_left
      (fun a ↦ P.forward.cut k l a ll kl),ku⟩,wk⟩

private theorem oppositeAt {x y : X} (r : Red (M.L x y)) : M.L y x ≠ M.L x y := by
  rw [M.L_conv sound.lawful x y]
  rcases r with e|e <;> rw [e] <;> decide

theorem universalTriangleAbove (hu : P.Universal u) (Q : Frame M)
    (inc : ∀ j, P.WallNeighbour u j → Q.forward.L j)
    (hit : ∀ F : Finset X, ∃ j, P.WallNeighbour u j ∧ ∀ x ∈ F, M.L x j = Q.f x)
    {i z y} (hi : P.WallNeighbour u i) (eq : M.L i u = Q.f u)
    (iz : M.L i z = M.L u i) (zu : M.L z u = M.L u i)
    (iy : M.L i y = M.L i u) (zy : M.L z y = 3) :
    Q.forward.H y ∧ P.W y ∧ M.L y u = 3 := by
  classical
  have r := hi.2
  have s := reverseRed M r
  have rz : Red (M.L z u) := zu.symm ▸ s
  have ri : Red (M.L i z) := iz.symm ▸ s
  have ry : Red (M.L i y) := iy.symm ▸ r
  have hz := ((P.forward.cover z).resolve_left
    fun l ↦ P.universalIsolated hu l (reverseRed M rz)).resolve_right
      (fun w ↦ P.universalNeighbours hu _ _ hi ⟨w,rz⟩ ri)
  have wy := ((P.forward.cover y).resolve_left
    fun l ↦ P.forward.cut _ _ hz l zy).resolve_left (fun h ↦ P.missed hu r _ h iy)
  obtain ⟨k,hk,e⟩ := hit {u,z,y}
  have ku : M.L k u = M.L u i := by
    rw [M.L_conv sound.lawful u k,e u (by simp),← eq,← M.L_conv sound.lawful i u]
  have nz := sameRed M rz (zu.trans ku.symm)
  have ny : ¬ Red (M.L y k) := by
    intro a
    have b := P.universalSign hk.1 hu hk.2 wy (reverseRed M a)
    have c : M.L y i = M.L u i := by
      rw [M.L_conv sound.lawful i y,iy,← M.L_conv sound.lawful i u]
    obtain ⟨d,rd,no⟩ := P.wall y wy
    have := no _ hk.1
    have := no _ hi.1
    have m := oppositeAt a
    have o := reverseRed M a
    unfold Red at *
    omega
  have sy := (or_assoc.mpr (Q.forward.cover y)).resolve_right fun w ↦
    ny (by rw [e y (by simp)]; exact Q.fw _ w)
  have sz := (or_assoc.mpr (Q.forward.cover z)).resolve_right fun w ↦
    nz (by rw [e z (by simp)]; exact Q.fw _ w)
  have qy := sy.resolve_left fun ly ↦ by
    have l := sz.resolve_right fun h ↦ Q.forward.cut _ _ h ly zy
    obtain ⟨d,rd,no⟩ := Q.forward.low _ (inc _ hi)
    have := no _ l
    have := no _ ly
    have := oppositeAt r
    unfold Red at *
    omega
  refine ⟨qy,wy,?_⟩
  have n := comparable M r iy rfl
  have n4 : M.L y u ≠ 4 := by
    intro a
    obtain ⟨t,ht,yt⟩ := P.universalWallAbove hu wy (flip M (.inr rfl) a)
    exact Q.forward.cut _ _ qy (inc _ ht) yt
  have n0 : M.L y u ≠ 0 := by
    intro a
    rw [(M.eq_zero_iff y u).mp a] at zy
    unfold Red at rz
    omega
  have b : M.L y u < 5 := M.lt _ _
  unfold Red at n
  omega

/-- Every completion of the triangle on u,i is red to every old wall
neighbour of i above u, with the same sign as towards u. -/
theorem universalCompletions (hu : P.Universal u) (Q : Frame M)
    (inc : ∀ j, P.WallNeighbour u j → Q.forward.L j)
    (hit : ∀ F : Finset X, ∃ j, P.WallNeighbour u j ∧ ∀ x ∈ F, M.L x j = Q.f x)
    {i z w} (hi : P.WallNeighbour u i) (eq : M.L i u = Q.f u)
    (iz : M.L i z = M.L u i) (zu : M.L z u = M.L u i)
    (ww : P.W w) (uw : M.L u w = 3) (iw : Red (M.L i w)) :
    M.L z w = M.L z u := by
  have e := P.universalSign hi.1 hu hi.2 ww iw
  have r := reverseRed M hi.2
  have n3 : M.L z w ≠ 3 := fun a ↦ by
    have h := (P.universalTriangleAbove hu Q inc hit hi eq iz zu e a).2.2
    have := flip M (.inl rfl) uw
    omega
  have ne : i ≠ z := by rintro rfl; rw [M.L_self] at iz; unfold Red at r; omega
  obtain ⟨y,iy,zy⟩ := bracket M hi.2 (.inl rfl) ne
  have yu := (P.universalTriangleAbove hu Q inc hit hi eq iz zu iy zy).2.2
  have yw := step M (.inl rfl) yu uw (comparable M hi.2 iy e)
  have zw : Red (M.L z w) := by
    by_contra n
    exact n3 (step M (.inl rfl) zy yw n)
  have neq : M.L z w ≠ M.L i u :=
    fun a ↦ sameRed M zw (a.trans e.symm) (reverseRed M (iz.symm ▸ r : Red (M.L i z)))
  have := oppositeAt hi.2
  have := hi.2
  unfold Red at *
  omega

/-- Both signs occur beyond any prescribed wall neighbour in the blue order. -/
theorem universalCofinal (hu : P.Universal u) {j} (hj : P.WallNeighbour u j)
    {d} (rd : Red d) :
    ∃ t, P.WallNeighbour u t ∧ M.L j t = 3 ∧ M.L u t = d := by
  classical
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
  obtain ⟨z,iz,zu⟩ := redPath M a ne (Ne.symm (oppositeAt ri))
  have nz : i ≠ z := by rintro rfl; rw [M.L_self] at iz; unfold Red at a; omega
  obtain ⟨y,iy,zy⟩ := bracket M ri (.inl rfl) nz
  obtain ⟨qy,wy,_⟩ := P.universalTriangleAbove hu Q inc hit ⟨wi,ri⟩ iu iz zu iy zy
  obtain ⟨k,hk,e⟩ := hit {j,u}
  have jk := (e j (by simp)).trans (inc _ hj)
  have uk := e u (by simp)
  by_cases eq : d = Q.f u
  · exact ⟨k,hk,jk,uk.trans eq.symm⟩
  have ku : M.L k u = M.L u i := by
    rw [M.L_conv sound.lawful u k,uk,← iu,← M.L_conv sound.lawful i u]
  obtain ⟨w,iw,ww,uw,hi⟩ := P.highWallAtUniversal hu ri {k,y}
  have yw := (hi y (by simp)).resolve_left (comparable M ri iy iw)
  have kw := (hi k (by simp)).resolve_left fun b ↦ by
    have x := P.universalSign hk.1 hu hk.2 ww b
    have o := oppositeAt ri
    have s := reverseRed M b
    have t := oppositeAt b
    have v := reverseRed M (iw.symm ▸ ri : Red (M.L i w))
    have m := oppositeAt (iw.symm ▸ ri : Red (M.L i w))
    obtain ⟨c,rc,no⟩ := P.wall w ww
    have := no _ wi
    have := no _ hk.1
    unfold Red at *
    omega
  obtain ⟨t,ht,wt⟩ := P.universalWallAbove hu ww uw
  have kt := step M (.inl rfl) kw wt (P.universalNeighbours hu _ _ hk ht)
  have jt := step M (.inl rfl) jk kt (P.universalNeighbours hu _ _ hj ht)
  have yt : Red (M.L y t) := by
    by_contra n
    exact Q.forward.cut _ _ qy (inc _ ht) (step M (.inl rfl) yw wt n)
  have ty := reverseRed M yt
  have yi := reverseRed M (iy.symm ▸ ri : Red (M.L i y))
  have b := P.universalSign ht.1 hu ht.2 wy ty
  have h := ht.2
  have v := reverseRed M h
  have m := oppositeAt h
  have n := oppositeAt yt
  have o := oppositeAt (iy.symm ▸ ri : Red (M.L i y))
  obtain ⟨c,rc,no⟩ := P.wall y wy
  have := no _ wi
  have := no _ ht.1
  refine ⟨t,ht,jt,?_⟩
  unfold Red at *
  omega

end RACatalog.S0N2.RA79.Frame
