/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import Solution.Theory.RA79.Available

/-!
# The order of the wall neighbours of a universal point in 79₈₃

Write I for the independent set of wall neighbours of u. Given u < w
in the wall and a point l below u in L that sees w with the sign
missing at w in the wall, every member of I below w is red to l.
Indeed a path w < k < l has k in I, ruling out l < i < w. If i < l,
replace l by a still earlier point of the same sign below i.

Such w can be chosen above any finite subset of I. Thus arbitrarily
low points in L have red contact with that entire finite subset, yet
each can be chosen above a further member of I.
-/

@[expose] public section

namespace RACatalog.S0N2.RA79.Frame

variable {X : Type*} {M : code.Rep X} (P : Frame M) {u : X}

def WallNeighbour (u i : X) := P.W i ∧ Red (M.L i u)

private theorem universalMiddle (hu : P.Universal u) {l w}
    (ll : P.forward.L l) (lu : M.L l u = 3) (uw : M.L u w = 3)
    (wl : Red (M.L w l)) : ∃ k, P.WallNeighbour u k ∧ M.L w k = 3 ∧ M.L k l = 3 := by
  obtain ⟨k,wk,kl⟩ := middle M (.inl rfl) wl
  have ku := diagonal M (.inl rfl) kl lu uw wk
  exact ⟨k,⟨((P.forward.cover k).resolve_left fun a ↦
    P.universalIsolated hu a (reverseRed M ku)).resolve_left
      (fun a ↦ P.forward.cut k l a ll kl),ku⟩,wk,kl⟩

private theorem noInside (hu : P.Universal u) {l w i}
    (ll : P.forward.L l) (lu : M.L l u = 3) (uw : M.L u w = 3)
    (wl : Red (M.L w l)) (hi : P.WallNeighbour u i) (iw : M.L i w = 3) :
    M.L l i ≠ 3 := by
  intro li
  obtain ⟨k,hk,wk,kl⟩ := P.universalMiddle hu ll lu uw wl
  exact P.universalNeighbours hu i k hi hk (diagonal M (.inl rfl) iw wk kl li)

theorem universalEarlier (hu : P.Universal u) {l w i}
    (ll : P.forward.L l) (lu : M.L l u = 3) (uw : M.L u w = 3)
    (wl : Red (M.L w l)) (miss : ∀ z, P.W z → M.L w z ≠ M.L w l)
    (hi : P.WallNeighbour u i) (iw : M.L i w = 3) : Red (M.L i l) := by
  by_contra n
  have il : M.L i l = 3 := by
    have nz : M.L i l ≠ 0 := by
      intro e
      have := hi.2
      rw [(M.eq_zero_iff i l).mp e,lu] at this
      unfold Red at this
      omega
    have n4 : M.L i l ≠ 4 := fun e ↦ P.noInside hu ll lu uw wl hi iw (flip M (.inr rfl) e)
    have b : M.L i l < 5 := M.lt i l
    unfold Red at n
    omega
  have ne : w ≠ i := by rintro rfl; rw [M.L_self] at iw; omega
  obtain ⟨z,wz,iz⟩ := bracket M wl (.inr rfl) ne
  have zi := flip M (.inr rfl) iz
  have zl := step M (.inl rfl) zi il (comparable M wl wz rfl)
  have lz := (P.forward.cover z).resolve_right fun t ↦
    miss _ (t.resolve_left (fun h ↦ P.forward.cut z l h ll zl)) wz
  have zu := step M (.inl rfl) zl lu fun r ↦ P.universalIsolated hu lz (reverseRed M r)
  exact P.noInside hu lz zu uw (wz.symm ▸ wl) hi iw zi

private theorem nextWall (hu : P.Universal u) {i} (hi : P.WallNeighbour u i)
    (F : Finset X) : ∃ w, P.W w ∧ M.L u w = 3 ∧ M.L i w = 3 ∧
      ∀ t ∈ F, Red (M.L t w) ∨ M.L t w = 3 := by
  classical
  obtain ⟨p,up,wp,_⟩ := P.lowWallAtUniversal hu hi.2 ∅
  have pu := reverseRed M (up.symm ▸ hi.2 : Red (M.L u p))
  obtain ⟨w,pw,ww,uw,top⟩ := P.highWallAtUniversal hu pu (insert i F)
  refine ⟨w,ww,uw,(top i (by simp)).resolve_left ?_,fun t m ↦ top t (Finset.mem_insert_of_mem m)⟩
  intro iw
  have e := P.universalSign hi.1 hu hi.2 ww iw
  have r := reverseRed M (pw.symm ▸ pu : Red (M.L p w))
  have wi := reverseRed M iw
  have a := M.L_conv sound.lawful p w
  rw [pw,M.L_conv sound.lawful u p,up] at a
  have b := M.L_conv sound.lawful i w
  rw [e] at b
  obtain ⟨d,rd,miss⟩ := P.wall w ww
  have := miss i hi.1
  have := miss p wp
  rcases hi.2 with t|t <;> rw [t] at a b <;> rcases rd with rfl|rfl <;> contradiction

private theorem universalLast (hu : P.Universal u) (F : Finset X) :
    ∃ i, P.WallNeighbour u i ∧
      ∀ j ∈ F, P.WallNeighbour u j → j = i ∨ M.L j i = 3 := by
  classical
  induction F using Finset.induction_on with
  | empty =>
    obtain ⟨p,up,w,_⟩ := P.lowWallAtUniversal hu (.inl rfl) ∅
    exact ⟨p,⟨w,reverseRed M (.inl up)⟩,by simp⟩
  | @insert x F _ ih =>
    obtain ⟨i,hi,top⟩ := ih
    by_cases h : P.WallNeighbour u x ∧ M.L i x = 3
    · refine ⟨x,h.1,fun j m hj ↦ ?_⟩
      rcases Finset.mem_insert.mp m with e | f
      · exact .inl e
      right
      rcases top j f hj with rfl | ji
      · exact h.2
      exact step M (.inl rfl) ji h.2 (P.universalNeighbours hu _ _ hj h.1)
    refine ⟨i,hi,fun j m hj ↦ ?_⟩
    rcases Finset.mem_insert.mp m with rfl | f
    · have n := P.universalNeighbours hu j i hj hi
      have b : M.L j i < 5 := M.lt j i
      have ne : M.L j i ≠ 4 := fun e ↦ h ⟨hj,flip M (.inr rfl) e⟩
      rw [← M.eq_zero_iff]
      unfold Red at n
      omega
    exact top j f hj

theorem universalOrder (hu : P.Universal u) (F : Finset X) :
    ∃ w l k, P.W w ∧ P.forward.L l ∧ P.WallNeighbour u k ∧
      M.L l u = 3 ∧ M.L u w = 3 ∧ M.L w k = 3 ∧ M.L k l = 3 ∧
      Red (M.L w l) ∧ (∀ z, P.W z → M.L w z ≠ M.L w l) ∧
      ∀ j ∈ F, (Red (M.L j w) ∨ M.L j w = 3) ∧ (Red (M.L j l) ∨ M.L j l = 4) ∧
        (P.WallNeighbour u j → M.L j k = 3 ∧ Red (M.L j l)) := by
  classical
  obtain ⟨i,hi,top⟩ := P.universalLast hu F
  obtain ⟨w,ww,uw,iw,high⟩ := P.nextWall hu hi F
  obtain ⟨d,rd,miss⟩ := P.wall w ww
  obtain ⟨l,wl,out,low⟩ := P.lowOutside w rd (insert u F)
  have ll := (P.forward.cover l).resolve_right fun t ↦ miss l (t.resolve_left out) wl
  have lu := flip M (.inr rfl) ((low u (by simp)).resolve_left (P.universalIsolated hu ll))
  have r : Red (M.L w l) := wl.symm ▸ rd
  have no : ∀ z, P.W z → M.L w z ≠ M.L w l := by rw [wl]; exact miss
  obtain ⟨k,hk,wk,kl⟩ := P.universalMiddle hu ll lu uw r
  refine ⟨w,l,k,ww,ll,hk,lu,uw,wk,kl,r,no,fun j m ↦
    ⟨high j m,low j (Finset.mem_insert_of_mem m),fun hj ↦ ?_⟩⟩
  have jk : M.L j k = 3 := by
    have ik := step M (.inl rfl) iw wk (P.universalNeighbours hu _ _ hi hk)
    rcases top j m hj with rfl | ji
    · exact ik
    exact step M (.inl rfl) ji ik (P.universalNeighbours hu _ _ hj hk)
  refine ⟨jk,?_⟩
  by_contra n
  have a := step M (.inl rfl) jk kl n
  have b := (low j (Finset.mem_insert_of_mem m)).resolve_left n
  omega

/-- The middle points of the resulting returns produce a second frame
whose wall contains u. All the old wall neighbours of u lie below it.
The two walls have independent intersection. -/
theorem universalFrame (hu : P.Universal u) :
    ∃ Q : Frame M, Q.W u ∧ (∀ i, P.WallNeighbour u i → Q.forward.L i) ∧
      Independent M (fun x ↦ P.W x ∧ Q.W x) ∧
      ∀ F : Finset X, ∃ i, P.WallNeighbour u i ∧ ∀ x ∈ F, M.L x i = Q.f x := by
  classical
  have : Nonempty X := ⟨u⟩
  choose w l k h using P.universalOrder hu
  have ret (F : Finset X) : Return M F (l F) (w F) (k F) := by
    obtain ⟨_,_,_,_,_,wk,kl,r,_,t⟩ := h F
    exact ⟨reverseRed M r,wk,kl,fun x m ↦ (t x m).2.1,fun x m ↦ (t x m).1⟩
  obtain ⟨Q,hit⟩ := frameOfReturns M l w k ret
  have kn (F : Finset X) : P.WallNeighbour u (k F) := (h F).2.2.1
  have wu : Q.W u := by
    obtain ⟨D,_,e⟩ := hit {u}
    have r := reverseRed M (kn D).2
    rw [e u (by simp)] at r
    have := Q.blue
    unfold Red at r
    exact (Q.cover u).resolve_left (fun b ↦ by have := Q.fl u b; omega) |>.resolve_left
      (fun b ↦ by have := Q.fh u b; omega)
  refine ⟨Q,wu,?_,?_,?_⟩
  · intro i hi
    obtain ⟨D,s,e⟩ := hit {i}
    obtain ⟨_,_,_,_,_,_,_,_,_,t⟩ := h D
    exact (e i (by simp)).symm.trans ((t i (s (by simp))).2.2 hi).1
  · rintro x y ⟨wx,qx⟩ ⟨wy,qy⟩ xy
    obtain ⟨D,_,e⟩ := hit {x,y}
    have xk : Red (M.L x (k D)) := by rw [e x (by simp)]; exact Q.fw _ qx
    have yk : Red (M.L y (k D)) := by rw [e y (by simp)]; exact Q.fw _ qy
    obtain ⟨d,rd,no⟩ := P.wall x wx
    have := no y wy
    have := no (k D) (kn D).1
    apply comparable M xy rfl _ yk
    unfold Red at *
    omega
  · intro F
    obtain ⟨D,_,e⟩ := hit F
    exact ⟨k D,kn D,e⟩

end RACatalog.S0N2.RA79.Frame
