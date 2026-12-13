/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Solution.Theory.RA79.UnsignedFour
public import Solution.Theory.RA79.UnsignedInvariant

/-! # Numbered rows of the eight probes on two four-support ends -/

@[expose] public section
namespace RACatalog.S0N2.RA79.UnsignedEnd.Four
open Deletion PageCover
noncomputable section
variable {X : Type*} {M : code.Rep X} {b : ℕ}

def side (k : Blue b) [Finite (Index M b)] (s : Fin 4 ≃ Index M b) (p : Probe M) : Side :=
  (s.symm (aim k (.inl rfl) p),s.symm (aim k (.inr rfl) p))

variable [Finite (Index M 3)] [Finite (Index M 4)]
  (s : Fin 4 ≃ Index M 3) (t : Fin 4 ≃ Index M 4)

def row (p : Probe M) : Row :=
  (side (.inl rfl) s p,side (.inr rfl) t p)

def arr : Array4 := fun k ↦
  if h : k.val < 4 then row s t (pick (s ⟨k.val,h⟩))
  else row s t (pick (t ⟨k.val - 4,by omega⟩))

theorem arrHi (i : Fin 4) : arr s t (hi i) = row s t (pick (s i)) := by
  unfold arr
  exact dite_eq_left i.isLt

theorem arrLo (i : Fin 4) : arr s t (lo i) = row s t (pick (t i)) := by
  unfold arr lo
  rw [dite_eq_right (by dsimp; omega)]
  congr 3
  exact Fin.ext (by simp)

end
end RACatalog.S0N2.RA79.UnsignedEnd.Four
