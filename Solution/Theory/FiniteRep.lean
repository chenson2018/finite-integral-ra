/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Theory.CycleCode

/-!
# Finite representations

A representation of a finite integral relation algebra on a finite set is given by a table of
atoms: the entry in row `i` and column `j` is the atom that holds between the points `i` and `j`.
`CycleCode.checkTable` checks that a table is a network, and
`IntegralAtom.representable_of_table` concludes that the complex algebra is representable.
-/

@[expose] public section

namespace Cslib.RelationAlgebra

namespace CycleCode

/-- The number with the given base 16 digits, least significant first. -/
def packRow (row : List ℕ) : ℕ := row.foldr (fun x acc => acc * 16 + x) 0

/-- The number with the given rows of `w` base 16 digits each, least significant first. -/
def pack (w : ℕ) (rows : List (List ℕ)) : ℕ :=
  rows.foldr (fun row acc => acc <<< (4 * w) + packRow row) 0

/-- The base 16 digit `i` of `T`. -/
def digit (T i : ℕ) : ℕ := (T >>> (4 * i)) &&& 15

variable (C : CycleCode)

/-- Check the entry in row `i` and column `j` of the table `T` on `n` points: it is an atom, it is
the identity atom exactly on the diagonal, all triangles on it are cycles, and all cycles on it
are witnessed. -/
def checkEntry (n T i j : ℕ) : Bool :=
  decide (digit T (i * n + j) < C.k) && (decide (digit T (i * n + j) = 0) == decide (i = j)) &&
    ((List.range n).all fun z =>
      C.cyc (digit T (i * n + z)) (digit T (z * n + j)) (digit T (i * n + j))) &&
    ((List.range C.k).all fun a => (List.range C.k).all fun b =>
      !C.cyc a b (digit T (i * n + j)) ||
        (List.range n).any fun z => digit T (i * n + z) == a && digit T (z * n + j) == b)

/-- Check that the table `T` on `n` points, in the format of `pack n`, is a network. -/
def checkTable (n T : ℕ) : Bool :=
  decide (0 < n) && (List.range n).all fun i => (List.range n).all fun j => C.checkEntry n T i j

variable {C}

/-- A table that passes `checkTable` is a network on `Fin n`. -/
def repOfCheckTable {n T : ℕ} (h : C.checkTable n T = true) : C.Rep (Fin n) :=
  have h (i j : Fin n) : C.checkEntry n T i j = true := by
    simp only [checkTable, Bool.and_eq_true, List.all_eq_true, List.mem_range] at h
    exact h.2 i i.isLt j j.isLt
  { L i j := digit T (i * n + j)
    lt i j := by
      have := h i j
      simp only [checkEntry, Bool.and_eq_true, decide_eq_true_eq] at this
      exact this.1.1.1
    eq_zero_iff i j := by
      have := h i j
      simp only [checkEntry, Bool.and_eq_true, beq_iff_eq, decide_eq_decide] at this
      rw [this.1.1.2, Fin.val_inj]
    cyc i j z := by
      have := h i j
      simp only [checkEntry, Bool.and_eq_true, List.all_eq_true, List.mem_range] at this
      exact this.1.2 z z.isLt
    wit i j a b ha hb hc := by
      have := h i j
      simp only [checkEntry, Bool.and_eq_true, List.all_eq_true, List.mem_range, Bool.or_eq_true,
        Bool.not_eq_true', List.any_eq_true, beq_iff_eq] at this
      obtain ⟨z, hz, hz₁, hz₂⟩ := (this.2 a ha b hb).resolve_left (by simp [hc])
      exact ⟨⟨z, hz⟩, hz₁, hz₂⟩ }

theorem pos_of_checkTable {n T : ℕ} (h : C.checkTable n T = true) : 0 < n := by
  simp only [checkTable, Bool.and_eq_true, decide_eq_true_eq] at h
  exact h.1

end CycleCode

namespace IntegralAtom

variable {s n : ℕ}

/-- The complex algebra of `ofCycles g` is representable when there is a table of atoms, given as
a list of rows of codes of atoms, that passes `CycleCode.checkTable`. -/
theorem representable_of_table {g : Finset (Cycle (Fin s) (Fin n))}
    [LawfulAtomStructure (ofCycles (g : Set (Cycle (Fin s) (Fin n))))] (t : List (List ℕ))
    (h : (cycleCode g).checkTable t.length (CycleCode.pack t.length t) = true) :
    Representable (ComplexAlgebra (ofCycles (g : Set (Cycle (Fin s) (Fin n))))) :=
  (cycleCodeSound g).representable_iff.mpr
    ⟨Fin t.length, ⟨⟨0, CycleCode.pos_of_checkTable h⟩⟩, ⟨CycleCode.repOfCheckTable h⟩⟩

end IntegralAtom

end Cslib.RelationAlgebra
