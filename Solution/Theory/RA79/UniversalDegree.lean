/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import Solution.Theory.RA79.FarWall

/-!
# Infinite degree among universal points in 79₈₃

A wall point red to a universal point misses that sign into H.
Unless it has arbitrarily high neighbours in the wall, a whole final
segment of the signed neighbourhood must consist of universal points.
-/

@[expose] public section

namespace RACatalog.S0N2.RA79.Frame

variable {X : Type*} {M : code.Rep X} (P : Frame M)

theorem manyUniversalContacts {z u} (wz : P.W z) (hu : P.Universal u)
    (zu : Red (M.L z u)) (nh : ¬ P.HighLeaves z) :
    Set.Infinite {t | P.Universal t ∧ M.L z t = M.L z u} := by
  classical
  have miss := P.missed hu zu
  have bad : ¬ ∀ F : Finset X, ∃ t, P.W t ∧ Red (M.L z t) ∧
      ∀ y ∈ F, Red (M.L y t) ∨ M.L y t = 3 := fun h ↦ nh ⟨wz,h⟩
  push Not at bad
  obtain ⟨F,no⟩ := bad
  obtain ⟨a,za,tail⟩ := highTail M z zu F
  have low (t) (zt : M.L z t = M.L z u) (at' : M.L a t = 3) : P.forward.L t := by
    apply (P.forward.cover t).resolve_right
    intro m
    obtain ⟨x,fx,n,b⟩ := no t (m.resolve_left fun h ↦ miss t h zt) (zt.symm ▸ zu)
    exact b ((tail t zt at' x fx).resolve_left n)
  intro fin
  obtain ⟨t,zt,hi⟩ := extreme M zu (.inl rfl) z (insert a fin.toFinset)
  have at' := (hi a (by simp)).resolve_left (comparable M zu za zt)
  have lt := low t zt at'
  have all (y) (hy : P.forward.H y) : Red (M.L t y) := by
    by_contra nr
    have ty : M.L t y = 3 := by
      have nz : M.L t y ≠ 0 := by
        intro e
        have eq := (M.eq_zero_iff t y).mp e
        change P.f t = 3 at lt
        change P.f y = 4 at hy
        rw [eq] at lt
        omega
      have n4 : M.L t y ≠ 4 := fun e ↦ P.forward.cut y t hy lt (flip M (.inr rfl) e)
      have b : M.L t y < 5 := M.lt _ _
      unfold Red at nr
      omega
    have ne : z ≠ y := by
      rintro rfl
      change P.f z = 4 at hy
      have := P.fw z wz
      unfold Red at this
      omega
    obtain ⟨v,zv,yv⟩ := bracket M zu (.inl rfl) ne
    have tv := step M (.inl rfl) ty yv (comparable M zu zt zv)
    have av := step M (.inl rfl) at' tv (comparable M zu za zv)
    exact P.forward.cut _ _ hy (low v zv av) yv
  have := hi t (Finset.mem_insert_of_mem (fin.mem_toFinset.mpr ⟨⟨lt,all⟩,zt⟩))
  rw [M.L_self] at this
  unfold Red at this
  omega

/-- Every centre with one universal contact and no arbitrarily high
leaves has infinitely many universal contacts. -/
theorem universalDegree {z u} (wz : P.W z) (hu : P.Universal u)
    (zu : Red (M.L z u)) (nh : ¬ P.HighLeaves z) :
    Set.Infinite {t | P.Universal t ∧ Red (M.L z t)} := by
  apply (P.manyUniversalContacts wz hu zu nh).mono
  rintro _ ⟨a,b⟩
  exact ⟨a,b.symm ▸ zu⟩

end RACatalog.S0N2.RA79.Frame
