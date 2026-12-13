/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import Solution.Theory.RA79.Transfers

/-!
# A missed interval on a blue chain in 79₈₃

Rotate a directed blue quadrilateral so both red diagonals point from
the last two vertices to the first two. A common source of the first
two vertices is comparable with both of the last two. Its red successors
cannot meet the open blue interval between those last two vertices.
-/

@[expose] public section

namespace RACatalog.S0N2.RA79

open Cslib.RelationAlgebra

variable {X : Type*} (M : code.Rep X)

private theorem quadrilateral [Nonempty X] :
    ∃ e d y z, M.L e d = 3 ∧ M.L d y = 3 ∧ M.L y z = 3 ∧ M.L z e = 3 ∧
      M.L y e = 1 ∧ M.L z d = 1 := by
  obtain ⟨y⟩ := ‹Nonempty X›
  obtain ⟨e,ye,_⟩ := M.wit y y 1 2 (by decide) (by decide) (by rw [M.L_self]; decide)
  obtain ⟨z,yz,ze⟩ := middle M (.inl rfl) (.inl ye)
  obtain ⟨d,ed,dy⟩ := middle M (.inl rfl) (reverseRed M (.inl ye))
  rcases diagonal M (.inl rfl) ze ed dy yz with zd | zd
  · exact ⟨e,d,y,z,ed,dy,yz,ze,ye,zd⟩
  · exact ⟨z,e,d,y,ze,ed,dy,yz,by rw [M.L_conv sound.lawful z d,zd]; rfl,ye⟩

/-- A blue interval misses the entire outgoing red neighbourhood of a
third point of a blue chain. The disjunction records the
three possible positions. -/
theorem missedInterval [Nonempty X] :
    ∃ u y z, M.L y z = 3 ∧
      ((M.L u y = 3 ∧ M.L u z = 3) ∨ (M.L y u = 3 ∧ M.L u z = 3) ∨
       (M.L y u = 3 ∧ M.L z u = 3)) ∧
      ∀ p, M.L u p = 1 → M.L y p = 3 → M.L p z ≠ 3 := by
  obtain ⟨e,d,y,z,ed,dy,yz,ze,ye,zd⟩ := quadrilateral M
  obtain ⟨u,eu,ud⟩ := M.wit e d 2 1 (by decide) (by decide) (by rw [ed]; decide)
  have ue : M.L u e = 1 := by rw [M.L_conv sound.lawful e u,eu]; rfl
  have ny := sameRed M (.inl ye) (ye.trans ue.symm)
  have nz := sameRed M (.inl zd) (zd.trans ud.symm)
  have ord (v : X) (nv : ¬ Red (M.L v u)) (ne : v ≠ u) :
      M.L v u = 3 ∨ M.L u v = 3 := by
    have pos := mt (M.eq_zero_iff v u).mp ne
    have lt : M.L v u < 5 := M.lt _ _
    unfold Red at nv
    by_cases h : M.L v u = 3
    · exact .inl h
    right
    rw [M.L_conv sound.lawful v u,show M.L v u = 4 by omega]
    rfl
  refine ⟨u,y,z,yz,?_,?_⟩
  · have yu : y ≠ u := by
      rintro rfl
      rw [M.L_conv sound.lawful d y,dy] at ud
      contradiction
    have zu : z ≠ u := by rintro rfl; omega
    rcases ord y ny yu with h | h
    · exact .inr ((ord z nz zu).symm.imp (fun k ↦ ⟨h,k⟩) (fun k ↦ ⟨h,k⟩))
    · exact .inl ⟨h,step M (.inl rfl) h yz (fun r ↦ nz (reverseRed M r))⟩
  · intro p up yp pz
    have dp := step M (.inl rfl) dy yp (comparable M (.inl rfl) ud up)
    have pe := step M (.inl rfl) pz ze (comparable M (.inl rfl) up ue)
    have de := step M (.inl rfl) dp pe (comparable M (.inl rfl) ud ue)
    rw [M.L_conv sound.lawful e d,ed] at de
    contradiction


/-- If blue chains have uniform extensions, at least one of the three
positions must miss this extension on every blue chain. -/
theorem uniformOmission [Nonempty X] (chain : Transfers M 3 3 3) :
    (∀ u y z p, M.L u y = 3 → M.L u z = 3 → M.L y z = 3 →
      M.L u p = 1 → M.L y p = 3 → M.L p z ≠ 3) ∨
    (∀ u y z p, M.L y u = 3 → M.L u z = 3 → M.L y z = 3 →
      M.L u p = 1 → M.L y p = 3 → M.L p z ≠ 3) ∨
    (∀ u y z p, M.L y u = 3 → M.L z u = 3 → M.L y z = 3 →
      M.L u p = 1 → M.L y p = 3 → M.L p z ≠ 3) := by
  obtain ⟨u,y,z,yz,ord,miss⟩ := missedInterval M
  have bad {v a b p q : X} (h : M.L u q = M.L v p) (k : M.L y q = M.L a p)
      (l : M.L z q = M.L b p) (vp : M.L v p = 1) (ap : M.L a p = 3)
      (pb : M.L p b = 3) : False := by
    apply miss q (h.trans vp) (k.trans ap)
    rw [M.L_conv sound.lawful z q,l,M.L_conv sound.lawful p b,pb]
    rfl
  rcases ord with ⟨uy,uz⟩ | ⟨yu,uz⟩ | ⟨yu,zu⟩
  · left
    intro v a b p va vb ab vp ap pb
    obtain ⟨q,h,k,l⟩ := chain u y z v a b p uy uz yz va vb ab
    exact bad h k l vp ap pb
  · right; left
    intro v a b p av vb ab vp ap pb
    obtain ⟨q,k,h,l⟩ := chain y u z a v b p yu yz uz av ab vb
    exact bad h k l vp ap pb
  · right; right
    intro v a b p av bv ab vp ap pb
    obtain ⟨q,k,l,h⟩ := chain y z u a b v p yz yu zu ab av bv
    exact bad h k l vp ap pb

end RACatalog.S0N2.RA79
