/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import Solution.Theory.RA79.TailClasses

/-!
# At most two universal points in a frame of 79₈₃

If lower points u and v are both red to all of H, they cannot have a
common missing sign d inside L. Choose x above v with that sign at u.
Then x belongs to the wall. A red path from v to x in direction d has
a middle point q outside L. It cannot be in H, since u and q see x with
the same sign. In the wall the universal point v would force the signs
from q to v and to x to coincide.

In particular the two extreme availability properties hold unconditionally.
-/

@[expose] public section

namespace RACatalog.S0N2.RA79.Frame

variable {X : Type*} {M : code.Rep X} (P : Frame M)

theorem universalUnique {u v : X} (hu : P.Universal u) (hv : P.Universal v)
    {d} (rd : Red d) (mu : ∀ x, P.forward.L x → M.L u x ≠ d)
    (mv : ∀ x, P.forward.L x → M.L v x ≠ d) : u = v := by
  by_contra ne
  obtain ⟨x,ux,vx⟩ := bracket M rd (.inl rfl) ne
  have wx := ((P.forward.cover x).resolve_left (fun l ↦ mu x l ux)).resolve_left
    (fun h ↦ by have := hv.2 x h; unfold Red at this; omega)
  have diff : v ≠ x := fun e ↦ by rw [e,M.L_self] at vx; omega
  obtain ⟨q,vq,qx⟩ := redPath M rd diff (show M.L v x ≠ d by unfold Red at rd; omega)
  have wq := ((P.forward.cover q).resolve_left (fun l ↦ mv q l vq)).resolve_left
    (fun h ↦ sameRed M (ux.symm ▸ rd : Red (M.L u x)) (ux.trans qx.symm) (hu.2 _ h))
  have eq := P.universalSign wq hv (reverseRed M (vq.symm ▸ rd : Red (M.L v q))) wx
    (qx.symm ▸ rd : Red (M.L q x))
  rw [M.L_conv sound.lawful v q,vq,qx] at eq
  rcases rd with rfl|rfl <;> contradiction

/-- There is at most one universal point for each of the two missing signs. -/
theorem universalBound :
    ∃ E : Finset X, E.card ≤ 2 ∧ ∀ u, P.Universal u → u ∈ E := by
  classical
  let U (d : ℕ) := {u | P.Universal u ∧ ∀ x, P.forward.L x → M.L u x ≠ d}
  have sub (d) (r : Red d) : (U d).Subsingleton :=
    fun _ hu _ hv ↦ P.universalUnique hu.1 hv.1 r hu.2 hv.2
  have size (A : Set X) (s : A.Subsingleton) : s.finite.toFinset.card ≤ 1 :=
    Finset.card_le_one.mpr fun _ i _ j ↦
      s (s.finite.mem_toFinset.mp i) (s.finite.mem_toFinset.mp j)
  have i := sub _ (.inl rfl)
  have j := sub _ (.inr rfl)
  refine ⟨i.finite.toFinset ∪ j.finite.toFinset,
    (Finset.card_union_le _ _).trans (Nat.add_le_add (size _ i) (size _ j)),fun u hu ↦ ?_⟩
  obtain ⟨d,rd,miss⟩ := P.forward.low _ hu.1
  rcases rd with rfl|rfl
  · exact Finset.mem_union_left _ (i.finite.mem_toFinset.mpr ⟨hu,miss⟩)
  exact Finset.mem_union_right _ (j.finite.mem_toFinset.mpr ⟨hu,miss⟩)

/-- Universal points on only one side are possible, since the other
side supplies arbitrarily accurate realizations. -/
theorem universalOrientation {u} (hu : P.Universal u) : P.b = 3 := by
  rcases P.blue with b|b
  · exact b
  obtain ⟨x,l,e⟩ := P.frequent {u}
  have xh : P.forward.H x := (P.fl _ l).trans b
  have r := hu.2 _ xh
  have h : M.L u x = 3 := (e u (Finset.mem_singleton_self _)).trans hu.1
  unfold Red at r
  omega

theorem tailImpossible {p a} (t : P.Tail p a) : False := by
  obtain ⟨E,_,s⟩ := P.universalBound
  obtain ⟨u,m,out,_⟩ := t.next E
  exact out (s _ (t.universal m))

theorem highAvailable : P.HighAvailable := by
  by_contra n
  obtain ⟨_,_,t⟩ := tailOfFailure n
  exact P.tailImpossible t

theorem lowAvailable : P.LowAvailable :=
  P.dualAvailableHigh.mp (BlueDual.reflect P).highAvailable

end RACatalog.S0N2.RA79.Frame
