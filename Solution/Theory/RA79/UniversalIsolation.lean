/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import Solution.Theory.RA79.NoUniversalTail

/-!
# A universal point is isolated on its own side in 79₈₃

Suppose u is red to all upper points but has a lower red neighbour x.
Using arrows for the sign from u to x, pick q → u with q < x. Thus q
is in the wall. A point z with x → z → q lies outside the wall by the
sign at q, and outside L by the sign at x. But in H, z has to be red
to u, and the triangles through x and q prescribe opposite directions.
-/

@[expose] public section

namespace RACatalog.S0N2.RA79.Frame

variable {X : Type*} {M : code.Rep X} (P : Frame M)

private theorem oppositeEdge {x y : X} (r : Red (M.L x y)) : M.L y x ≠ M.L x y := by
  rw [M.L_conv sound.lawful x y]
  rcases r with e|e <;> rw [e] <;> decide

private theorem sameSign {A : X → Prop} (b : Block M A)
    {x y z} (ax : A x) (ay : A y) (az : A z)
    (r : Red (M.L x y)) (s : Red (M.L x z)) : M.L x y = M.L x z := by
  obtain ⟨d,rd,miss⟩ := b _ ax
  have := miss _ ay
  have := miss _ az
  unfold Red at *
  omega

theorem universalIsolated {u} (hu : P.Universal u) {x} (lx : P.forward.L x) :
    ¬ Red (M.L u x) := by
  intro ux
  have ne : u ≠ x := fun e ↦ by rw [e,M.L_self] at ux; unfold Red at ux; omega
  obtain ⟨q,uq,qx⟩ := bracket M (reverseRed M ux) (.inr rfl) ne
  have du := oppositeEdge ux
  have qu : M.L q u = M.L u x := by
    rw [M.L_conv sound.lawful u q,uq,← M.L_conv sound.lawful x u]
  have ruq : Red (M.L u q) := uq.symm ▸ reverseRed M ux
  have wq := ((P.forward.cover q).resolve_left fun l ↦ du
    (uq.symm.trans (sameSign P.forward.low hu.1 l lx ruq ux))).resolve_left
      (fun h ↦ P.forward.cut q x h lx (flip M (.inr rfl) qx))
  have nx : x ≠ q := fun e ↦ by rw [e,M.L_self] at qx; omega
  obtain ⟨z,xz,zq⟩ := redPath M ux nx (by unfold Red at ux; omega)
  have rxz : Red (M.L x z) := xz.symm ▸ ux
  have rzq : Red (M.L z q) := zq.symm ▸ ux
  have hz : P.forward.H z := ((P.forward.cover z).resolve_left (fun l ↦ du
    ((sameSign P.forward.low lx hu.1 l (reverseRed M ux) rxz).trans xz))).resolve_right
      fun w ↦ oppositeEdge rzq
        (((P.universalSign wq hu (reverseRed M ruq) w (reverseRed M rzq)).trans
          qu).trans zq.symm)
  have r := hu.2 _ hz
  have a : M.L u z ≠ M.L u x := fun e ↦ comparable M ux e rfl (reverseRed M rxz)
  have b : M.L z u ≠ M.L u x := fun e ↦ comparable M ux e zq ruq
  have h := reverseRed M r
  have k := oppositeEdge r
  unfold Red at *
  omega

theorem universalSubsingleton : Set.Subsingleton {u | P.Universal u} :=
  fun _ hu _ hv ↦ P.universalUnique hu hv (.inl rfl)
    (fun _ l e ↦ P.universalIsolated hu l (.inl e))
    (fun _ l e ↦ P.universalIsolated hv l (.inl e))

/-- All red wall neighbours of a universal point form an independent set. -/
theorem universalNeighbours {u} (hu : P.Universal u) :
    Independent M (fun x ↦ P.W x ∧ Red (M.L x u)) := by
  rintro x y ⟨wx,xu⟩ ⟨wy,yu⟩ xy
  exact comparable M xu rfl (P.universalSign wx hu xu wy xy) (reverseRed M yu)

/-- Each of these neighbours has arbitrarily high leaves in the wall. -/
theorem universalHighLeaves {u x} (hu : P.Universal u) (wx : P.W x)
    (xu : Red (M.L x u)) : P.HighLeaves x := by
  obtain ⟨y,wy,xy⟩ := (P.degreeOfMiss xu (P.missed hu xu)).nonempty
  refine ⟨wx,fun F ↦ ?_⟩
  obtain ⟨h,s,xh,top⟩ := P.highAvailable x y wx wy (xy.symm ▸ xu) F
  have e := xh.trans xy
  exact ⟨h,s.resolve_left (fun l ↦ P.missed hu xu _ l e),e.symm ▸ xu,top⟩

end RACatalog.S0N2.RA79.Frame
