/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Solution.Theory.RA79.ColourDomains

/-! # Finite tests on two sets of five extreme columns

Indices 0 through 4 are high and 5 through 9 are low. Additional indices
are arbitrary probes, in particular the two endpoints of a tested edge.
Each red sign has a unique target at each end.
-/

@[expose] public section
namespace RACatalog.S0N2.RA79
open Filter Deletion PageCover PageCover.Probe
namespace EndColumn
open Domain

structure Grid where
  R : ℕ → ℕ → Fin 5
  slot : ℕ → Bool → Bool → Fin 5
  hi : ∀ i (j : Fin 5), holds 14 (R i j.val)
  lo : ∀ i (j : Fin 5), holds 22 (R i (5 + j.val))
  mark : ∀ i (low neg : Bool) (j : Fin 5), i < 10 →
    (R i ((if low then 5 else 0) + j.val) = (if neg then 2 else 1) ↔ slot i low neg = j)
  weak : ∀ i (low neg : Bool) (j : Fin 5),
    (R i ((if low then 5 else 0) + j.val) = (if neg then 2 else 1) → slot i low neg = j) ∧
    (slot i low neg = j → holds 6 (R i ((if low then 5 else 0) + j.val)))
  first : ∀ i : Fin 5, slot i.val false false = i + 1
  second : ∀ i : Fin 5, slot i.val false true = i + 2
  third : ∀ i : Fin 5, slot (5 + i.val) false false = i + 1
  separate : ∀ i j : Fin 5, i ≠ j →
    holds 6 (R (5 + i.val) (5 + j.val)) ∨ holds 6 (R (5 + j.val) (5 + i.val))
  tr : ∀ i j k, tri5 (R i j) (R j k) (R i k) = true
  turn : ∀ h l : Fin 5, holds 6 (R (5 + l.val) h.val) →
    ∃ A : ℕ → Fin 5, (∀ i, holds 30 (A i)) ∧
      (∀ i, tri5 (R i h.val) 3 (A i) = true) ∧
      (∀ i, tri5 (A i) 3 (R i (5 + l.val)) = true) ∧
      (∀ i j, tri5 (R i j) (A j) (A i) = true)

namespace Grid
noncomputable section
variable (g : Grid)

theorem middleExists (h l : Fin 5) :
    ∃ A : ℕ → Fin 5, (∀ i, holds 30 (A i)) ∧ (holds 6 (g.R (5 + l.val) h.val) →
      (∀ i, tri5 (g.R i h.val) 3 (A i) = true) ∧
      (∀ i, tri5 (A i) 3 (g.R i (5 + l.val)) = true) ∧
      (∀ i j, tri5 (g.R i j) (A j) (A i) = true)) := by
  by_cases e : holds 6 (g.R (5 + l.val) h.val)
  · obtain ⟨A,u,v⟩ := g.turn h l e
    exact ⟨A,u,fun _ ↦ v⟩
  exact ⟨fun _ ↦ 1,fun _ ↦ (by decide : holds 30 1),fun f ↦ (e f).elim⟩

def mid (h l : Fin 5) := (g.middleExists h l).choose

theorem midNZ (h l : Fin 5) (i : ℕ) : holds 30 (g.mid h l i) :=
  (g.middleExists h l).choose_spec.1 i

theorem before (h l : Fin 5) (i : ℕ) (e : holds 6 (g.R (5 + l.val) h.val)) :
    tri5 (g.R i h.val) 3 (g.mid h l i) = true :=
  ((g.middleExists h l).choose_spec.2 e).1 i

theorem after (h l : Fin 5) (i : ℕ) (e : holds 6 (g.R (5 + l.val) h.val)) :
    tri5 (g.mid h l i) 3 (g.R i (5 + l.val)) = true :=
  ((g.middleExists h l).choose_spec.2 e).2.1 i

theorem across (h l : Fin 5) (i j : ℕ) (e : holds 6 (g.R (5 + l.val) h.val)) :
    tri5 (g.R i j) (g.mid h l j) (g.mid h l i) = true :=
  ((g.middleExists h l).choose_spec.2 e).2.2 i j

theorem single {x y : Fin 5} (h : x = y) : holds (2 ^ y.val) x := by
  subst x
  revert y
  decide +kernel

theorem three : holds 8 (3 : Fin 5) := by decide

end
end Grid
end EndColumn
end RACatalog.S0N2.RA79
