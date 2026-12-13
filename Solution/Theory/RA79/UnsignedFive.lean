/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Solution.Theory.RA79.UnsignedGridRealize
public import Solution.Theory.RA79.UnsignedGridConflict
public import Solution.Theory.RA79.UnsignedRegular

/-! # Excluding five unsigned supports at both ends -/

@[expose] public section
namespace RACatalog.S0N2.RA79.UnsignedEnd
open Deletion PageCover
variable {X : Type*} {M : code.Rep X} {a b : ℕ}

private theorem separateOfSlots (k : Blue b) (r : Red a) [Finite (Index M b)]
    (s : Fin 5 ≃ Index M b) (p : Probe M)
    (ne : slotFor k r s p false ≠ slotFor k r s p true) : Separate k p := by
  intro same
  apply ne
  change s.symm (aim k r p) = s.symm (aim k (rr r) p)
  apply congrArg s.symm
  rcases r with rfl|rfl
  · exact same
  exact same.symm

/-- Rotate the two numberings together. At each offset, the low row numbered
zero aims at the high row numbered zero, so both mixed tests apply. -/
theorem noFive [Nonempty X] (h : ¬ Interleaving M 3) (l : ¬ Interleaving M 4)
    [Fintype (Index M 3)] [Fintype (Index M 4)]
    (high : Fintype.card (Index M 3) = 5) (low : Fintype.card (Index M 4) = 5) : False := by
  obtain ⟨a,r,s,t,one,two,three,_⟩ := numbered h l high low
  have mixed (j : Fin 5) :
      Separate (.inl rfl) (pick (t j)) ∧ Separate (.inr rfl) (pick (s (j + 1))) := by
    let u := (Equiv.addRight (j + 1)).trans s
    let v := (Equiv.addRight j).trans t
    have shift (i d : Fin 5) : u (i + d) = s (i + (j + 1) + d) :=
      congrArg s (add_right_comm i d (j + 1))
    obtain ⟨g,H,L,E⟩ := realize h l r u v
      (fun i ↦ (one (i + (j + 1))).trans (shift i 1).symm)
      (fun i ↦ (two (i + (j + 1))).trans (shift i 2).symm)
      (fun i ↦ (three (i + j)).trans (congrArg s (add_assoc i j 1)))
    have lh := Grid.fromLow g
    have hl := Grid.fromHigh g
    have vz : v 0 = t j := congrArg t (zero_add j)
    have uz : u 0 = s (j + 1) := congrArg s (zero_add (j + 1))
    rw [E,L,vz] at lh
    rw [E,H,uz] at hl
    exact ⟨separateOfSlots (.inl rfl) r u _ lh,separateOfSlots (.inr rfl) r v _ hl⟩
  apply noRegular h l high low
  · intro i
    obtain ⟨j,rfl⟩ := t.surjective i
    exact (mixed j).1
  intro i
  obtain ⟨j,rfl⟩ := s.surjective i
  have sep := (mixed (j - 1)).2
  rwa [sub_add_cancel] at sep

end RACatalog.S0N2.RA79.UnsignedEnd
