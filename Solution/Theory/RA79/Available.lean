/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import Solution.Theory.RA79.UniversalIsolation

/-!
# Cofinal and coinitial points outside the respective sides in 79₈₃

In every signed red neighbourhood we can go arbitrarily high outside
the lower class and arbitrarily low outside the upper class. The centre
can belong to any class. If a universal point exists, every red neighbour
of it has arbitrarily high contacts in the wall, of the sign at that point.
-/

@[expose] public section

namespace RACatalog.S0N2.RA79.Frame

variable {X : Type*} {M : code.Rep X} (P : Frame M)

theorem beyond {p x} (r : Red (M.L p x)) :
    ∃ z, M.L p z = M.L p x ∧ M.L x z = 3 ∧ ¬ P.forward.L z := by
  classical
  obtain ⟨E,_,s⟩ := P.universalBound
  obtain ⟨a,pa,hi⟩ := extreme M r (.inl rfl) p (insert x E)
  have xa := (hi x (by simp)).resolve_left (comparable M r rfl pa)
  by_cases l : P.forward.L a
  · have bad : ¬ ∀ h, P.forward.H h → Red (M.L a h) := by
      intro n
      have := hi a (Finset.mem_insert_of_mem (s a ⟨l,n⟩))
      rw [M.L_self] at this
      unfold Red at this
      omega
    push Not at bad
    obtain ⟨h,hh,nr⟩ := bad
    have ah : M.L a h = 3 := by
      have nz : M.L a h ≠ 0 := by
        intro e
        change P.f a = 3 at l
        change P.f h = 4 at hh
        rw [(M.eq_zero_iff _ _).mp e,hh] at l
        contradiction
      have n4 : M.L a h ≠ 4 := fun e ↦ P.forward.cut h a hh l (flip M (.inr rfl) e)
      have b : M.L a h < 5 := M.lt _ _
      unfold Red at nr
      omega
    have ne : p ≠ h := fun e ↦ nr (e ▸ reverseRed M (pa.symm ▸ r : Red (M.L p a)))
    obtain ⟨z,pz,hz⟩ := bracket M r (.inl rfl) ne
    have az := step M (.inl rfl) ah hz (comparable M r pa pz)
    exact ⟨z,pz,step M (.inl rfl) xa az (comparable M r rfl pz),
      fun lz ↦ P.forward.cut h z hh lz hz⟩
  exact ⟨a,pa,xa,l⟩

theorem highOutside (p : X) {d} (rd : Red d) (F : Finset X) :
    ∃ z, M.L p z = d ∧ ¬ P.forward.L z ∧ ∀ t ∈ F, Red (M.L t z) ∨ M.L t z = 3 := by
  obtain ⟨x,px,top⟩ := highTail M p rd F
  obtain ⟨z,pz,xz,out⟩ := P.beyond (px.symm ▸ rd : Red (M.L p x))
  exact ⟨z,pz.trans px,out,top z (pz.trans px) xz⟩

theorem lowOutside (p : X) {d} (rd : Red d) (F : Finset X) :
    ∃ z, M.L p z = d ∧ ¬ P.forward.H z ∧ ∀ t ∈ F, Red (M.L t z) ∨ M.L t z = 4 := by
  obtain ⟨z,pz,n,lo⟩ := (BlueDual.reflect P).highOutside p rd F
  refine ⟨z,(BlueDual.invol _).symm.trans ((congrArg BlueDual.swap pz).trans (BlueDual.fixed rd)),
    fun h ↦ n ((BlueDual.low P _).mpr h),fun t m ↦ ?_⟩
  exact (lo t m).imp (BlueDual.red _).mp
    (fun eq ↦ (BlueDual.invol _).symm.trans (congrArg BlueDual.swap eq))

theorem highWallAtUniversal {u p} (hu : P.Universal u) (r : Red (M.L p u)) (F : Finset X) :
    ∃ z, M.L p z = M.L p u ∧ P.W z ∧ M.L u z = 3 ∧
      ∀ t ∈ F, Red (M.L t z) ∨ M.L t z = 3 := by
  classical
  obtain ⟨z,pz,n,hi⟩ := P.highOutside p r (insert u F)
  exact ⟨z,pz,((P.forward.cover z).resolve_left n).resolve_left
    (fun h ↦ P.missed hu r z h pz),
    (hi u (by simp)).resolve_left (comparable M r rfl pz),
    fun t m ↦ hi t (Finset.mem_insert_of_mem m)⟩

theorem lowWallAtUniversal {u} (hu : P.Universal u) {d} (rd : Red d) (F : Finset X) :
    ∃ z, M.L u z = d ∧ P.W z ∧ ∀ t ∈ F, Red (M.L t z) ∨ M.L t z = 4 := by
  obtain ⟨z,uz,n,lo⟩ := P.lowOutside u rd F
  exact ⟨z,uz,((P.forward.cover z).resolve_left
    (fun l ↦ P.universalIsolated hu l (uz.symm ▸ rd))).resolve_left n,lo⟩

end RACatalog.S0N2.RA79.Frame
