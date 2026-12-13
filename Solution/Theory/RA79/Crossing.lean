/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import Solution.Theory.RA79.UniversalThin
import Mathlib.Data.Fintype.Pigeonhole

/-!
# Excluding a universal tail under thinness in 79₈₃

When the new upper side sits almost entirely inside the old lower
side and the new lower side lies almost in the old wall, a red path
of length two between suitably chosen points of both walls forces
a directed blue triangle.
-/

@[expose] public section

namespace RACatalog.S0N2.RA79.Frame

variable {X : Type*} {M : code.Rep X} (P Q : Frame M)

/-- If the first step uses a sign missing in the second wall at x and
the reversed second step uses a sign missing in the first wall at y,
the intermediate point cannot be in the second upper class. -/
theorem noUpperPath (small : Set.Finite {v | Q.forward.H v ∧ ¬ P.forward.L v})
    {x t y} (r : Red (M.L x t)) (s : Red (M.L y t))
    (miss : ∀ v, Q.W v → M.L x v ≠ M.L x t)
    (other : ∀ v, P.W v → M.L y v ≠ M.L y t) : ¬ Q.forward.H t := by
  classical
  intro ht
  obtain ⟨E,k⟩ := P.forward.control s other
  obtain ⟨b,yb,high⟩ := extreme M s (.inl rfl) y (insert t (E ∪ small.toFinset))
  have hb := ((k b yb).2 fun u m ↦ high u (by simp [m])).1
  have tb := (high t (by simp)).resolve_left (comparable M s rfl yb)
  have nx : x ≠ b := by
    rintro rfl
    rw [flip M (.inl rfl) tb] at r
    unfold Red at r
    omega
  obtain ⟨c,xc,bc⟩ := bracket M r (.inl rfl) nx
  have lc : Q.forward.L c := by
    apply (Q.forward.cover _).resolve_right
    rintro (h | w)
    · have lc : ¬ P.forward.L c := fun a ↦ P.forward.cut _ _ hb a bc
      have m := small.mem_toFinset.mpr (show c ∈ {v | Q.forward.H v ∧ ¬ P.forward.L v}
        from ⟨h,lc⟩)
      have u := high c (by simp [m])
      rw [flip M (.inl rfl) bc] at u
      unfold Red at u
      omega
    exact miss c w xc
  exact Q.forward.cut _ _ ht lc (step M (.inl rfl) tb bc (comparable M r rfl xc))

/-- A pair of almost inclusions prevents an infinite overlap of walls.
Choose two points agreeing in their labels on the finite exception set
and in the red sign they use inside the old wall. -/
theorem finiteOfCrossing (hl : Set.Finite {v | Q.forward.H v ∧ ¬ P.forward.L v})
    (lw : Set.Finite {v | Q.forward.L v ∧ ¬ P.W v}) :
    Set.Finite {v | P.W v ∧ Q.W v} := by
  classical
  have ll : Set.Finite {v | P.forward.L v ∧ Q.forward.L v} := by
    apply lw.subset
    rintro x ⟨a,b⟩
    refine ⟨b,fun w ↦ ?_⟩
    have := P.fw x w
    change P.f x = 3 at a
    unfold Red at this
    omega
  by_contra inf
  let D := {v // P.W v ∧ Q.W v}
  have : Infinite D := Set.infinite_coe_iff.mpr inf
  choose d e rd re ne _ _ left right using fun x : D ↦
    P.wallSignsOfSmall Q ll x.property.1 x.property.2
  let profile (x : D) : Fin 5 × (↥lw.toFinset → Fin 5) :=
    (⟨d x,by have := rd x; unfold Red at this; omega⟩,fun t ↦ ⟨_,M.lt x.val t.val⟩)
  obtain ⟨x,y,xy,eq⟩ := Finite.exists_ne_map_eq_of_infinite profile
  have same : d x = d y := congrArg (fun f ↦ f.1.val) eq
  have different : x.val ≠ y.val := fun a ↦ xy (Subtype.ext a)
  have rev {u v : X} (uv : Red (M.L u v)) : M.L v u ≠ M.L u v := by
    rw [M.L_conv sound.lawful u v]
    rcases uv with r | r <;> rw [r] <;> decide
  have miss : M.L x.val y.val ≠ d x := by
    intro f
    have r : Red (M.L x.val y.val) := f.symm ▸ rd x
    exact rev r ((left y x.val x.property.1 (reverseRed M r)).trans
      (same.symm.trans f.symm))
  obtain ⟨t,xt,ty⟩ := redPath M (rd x) different miss
  have rx : Red (M.L x.val t) := xt.symm ▸ rd x
  have rt : Red (M.L t y.val) := ty.symm ▸ rd x
  have ry := reverseRed M rt
  have nx (u) (qu : Q.W u) (f : M.L x.val u = M.L x.val t) : False :=
    ne x ((xt.symm.trans f.symm).trans (right x u qu (f.symm ▸ rx)))
  have ny (u) (pu : P.W u) (f : M.L y.val u = M.L y.val t) : False :=
    rev rt (f.symm.trans ((left y u pu (f.symm ▸ ry)).trans (same.symm.trans ty.symm)))
  have lt := (Q.forward.cover t).resolve_right fun m ↦ m.elim
    (P.noUpperPath Q hl rx ry nx ny) (fun w ↦ nx t w rfl)
  have m := lw.mem_toFinset.mpr (show t ∈ {v | Q.forward.L v ∧ ¬ P.W v}
    from ⟨lt,fun w ↦ ny t w rfl⟩)
  have equal : M.L x.val t = M.L y.val t :=
    congrArg (fun f ↦ (f.2 ⟨t,m⟩).val) eq
  exact rev rt (equal.symm.trans (xt.trans ty.symm))

theorem highAvailableOfThin (few : ∀ A, Rich M A → ThinPairs M A) : P.HighAvailable := by
  by_contra fail
  obtain ⟨R,r⟩ := P.lowerOverlapOfFailure (few _ P.richW)
    (few _ (P.colourRich (.inl rfl))) fail
  exact r.ww (P.finiteOfCrossing R (r.hl (few _ (R.colourRich (.inr rfl))) fail) r.ql.finite)

theorem lowAvailableOfThin (few : ∀ A, Rich M A → ThinPairs M A) : P.LowAvailable := by
  apply P.dualAvailableHigh.mp
  apply (BlueDual.reflect P).highAvailableOfThin
  intro A r
  simpa only [ThinPairs,BlueDual.dual,BlueDual.red] using few A ((BlueDual.rich M).mp r)

end RACatalog.S0N2.RA79.Frame
