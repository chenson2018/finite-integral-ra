/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import Solution.Theory.RA79.Residues
import Mathlib.Tactic.Abel

/-!
# The four or five cosets of a putative abelian model of 79₈₃

Write a and b for the two wall residues. The lower residues are among
-a and -b. The low translation rule puts a full coset on the lower side.
After choosing the order of the wall residues, b = a + a.
-/

@[expose] public section

namespace RACatalog.S0N2.RA79.Recurrent

variable {X Y : Type*} [AddCommGroup X] [AddCommGroup Y] {M : code.Rep X}
  {P : Recurrent M}

structure Chart (C : Coordinates P Y) (a b : Y) (d : ℕ) : Prop where
  sign : Red d
  nonzero : a ≠ 0
  other : b ≠ 0
  diff : a ≠ b
  first : ∀ x, P.Wing d x → C.q x = a
  second : ∀ x, P.Wing (3-d) x → C.q x = b
  low : ∀ x, P.L x → C.q x = -a ∨ C.q x = -b

namespace Chart

variable {C : Coordinates P Y} {a b : Y} {d : ℕ} (T : Chart C a b d)

include T

theorem swap : Chart C b a (3-d) := by
  have rd := T.sign
  refine ⟨by unfold Red at rd ⊢; omega,T.other,T.nonzero,T.diff.symm,T.second,?_,
    fun x hx ↦ (T.low x hx).symm⟩
  rw [show 3-(3-d) = d by unfold Red at rd; omega]
  exact T.first

theorem wall (x) (w : P.W x) : C.q x = a ∨ C.q x = b := by
  obtain ⟨e,re,we⟩ := P.wing w
  by_cases eq : e = d
  · exact .inl (T.first _ (eq ▸ we))
  have rd := T.sign
  exact .inr (T.second _ ((show e = 3-d by unfold Red at re rd; omega) ▸ we))

theorem all (t : Y) : t = 0 ∨ t = a ∨ t = b ∨ t = -a ∨ t = -b := by
  obtain ⟨x,rfl⟩ := C.onto t
  rcases P.cover x with l | h | w
  · exact .inr (.inr (.inr (T.low x l)))
  · exact .inl ((C.zero _).mpr h)
  · rcases T.wall _ w with e | e <;> simp [e]

theorem twice (na : -a ≠ a) (nb : -a ≠ b) : a+a = b ∨ a+a = -b := by
  have a0 := T.nonzero
  have b0 := T.other
  have ne := T.diff
  have dbl : a+a ≠ -a := by
    intro h
    have u := T.all (b+a)
    have v := T.all (b-a)
    rw [sub_eq_add_neg] at v
    have p : b+a = -b := by
      rcases u with e | e | e | e | e
      · exact (nb (eq_neg_of_add_eq_zero_left e).symm).elim
      · exact (b0 (add_right_cancel (e.trans (zero_add a).symm))).elim
      · exact (a0 (add_left_cancel (e.trans (add_zero b).symm))).elim
      · exact (ne (add_right_cancel (h.trans e.symm))).elim
      · exact e
    have q : b + -a = -b := by
      rcases v with e | e | e | e | e
      · exact (ne (sub_eq_zero.mp (show b-a = 0 by rwa [sub_eq_add_neg])).symm).elim
      · exact (nb (h.symm.trans (sub_eq_iff_eq_add.mp
          (show b-a = a by rwa [sub_eq_add_neg])).symm)).elim
      · exact (a0 (neg_eq_zero.mp (add_left_cancel (e.trans (add_zero b).symm)))).elim
      · exact (b0 (add_right_cancel (e.trans (zero_add _).symm))).elim
      · exact e
    exact na (add_left_cancel (q.trans p.symm))
  have u := T.all (a+a)
  grind

theorem orient (tr : TranslationInvariant M) (ind : Independent M P.H) :
    ∃ u v e, Chart C u v e ∧ -u ≠ u ∧ -u ≠ v ∧ u+u = v := by
  obtain ⟨x,n0,n1,n2⟩ := C.fourth tr ind a b
  have pick : ∃ u v e, Chart C u v e ∧ -u ≠ u ∧ -u ≠ v := by
    rcases T.all (C.q x) with h | h | h | h | h
    · contradiction
    · contradiction
    · contradiction
    · exact ⟨_,_,_,T,by rwa [← h],by rwa [← h]⟩
    · exact ⟨_,_,_,T.swap,by rwa [← h],by rwa [← h]⟩
  obtain ⟨u,v,e,S,n,m⟩ := pick
  rcases S.twice n m with h | h
  · exact ⟨_,_,_,S,n,m,h⟩
  by_cases k : -v = v
  · exact ⟨_,_,_,S,n,m,h.trans k⟩
  have j : -v ≠ u := fun eq ↦ m (by rw [← eq,neg_neg])
  refine ⟨_,_,_,S.swap,k,j,?_⟩
  rcases S.swap.twice k j with g | g
  · exact g
  · have := S.diff
    grind

end Chart

namespace Coordinates

variable (C : Coordinates P Y) (tr : TranslationInvariant M) (ind : Independent M P.H)

include tr ind in
theorem chart : ∃ a b, Chart C a b 1 := by
  obtain ⟨x,y,wx,wy,xy⟩ := P.wallEdge
  have yx : M.L y x = 2 := by rw [M.L_conv sound.lawful x y,xy]; rfl
  have a := P.otherWing wx wy (.inl xy)
  have b := P.otherWing wy wx (.inr yx)
  rw [xy] at a
  rw [yx] at b
  refine ⟨C.q y,C.q x,.inl rfl,C.notWall wy,C.notWall wx,(C.proper tr ind (.inl xy)).symm,
    fun z wz ↦ C.wingValue tr ind (.inl rfl) _ _ wz a,
    fun z wz ↦ C.wingValue tr ind (.inr rfl) _ _ wz b,?_⟩
  intro l ll
  obtain ⟨_,h,_,hh,_⟩ := P.extremes ∅
  obtain ⟨d,rd,mv⟩ := P.moveHigh tr ll hh
  have eq (z) (w : P.Wing d z) : C.q l = -C.q z := by
    have t := (C.zero _).mpr (mv z w)
    rw [C.affine,(C.zero _).mpr hh,sub_zero,add_comm] at t
    exact eq_neg_of_add_eq_zero_left t
  rcases rd with rfl | rfl
  · exact .inl (eq y a)
  · exact .inr (eq x b)

end Coordinates

end RACatalog.S0N2.RA79.Recurrent
