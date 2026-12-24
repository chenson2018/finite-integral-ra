/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Theory.RA1042.MixedSpec

@[expose] public section
namespace RACatalog.S2N1.RA1042

structure Diagram where
  n : ℕ
  w : ℕ
  cls : ℕ → Block
  arr : ℕ → ℕ → Prop

namespace Diagram
variable (D : Diagram)

def May (i j : ℕ) : Prop :=
  D.arr i j ∨ (i < 5 ∧ j < 5 ∧ D.cls i ≠ D.cls j ∧
    ¬ (i = 2 ∧ j = 0) ∧ ¬ (i = 0 ∧ j = 3))

def Pred (i : ℕ) (P : ℕ → Prop) : Prop :=
  ∃ c, D.cls i ≠ c ∧ ∀ k < 5, D.cls k = c → P k

structure Valid : Prop where
  size : 5 ≤ D.w ∧ D.w < D.n
  old : ∀ i < 5, D.cls i = if i < 2 then 0 else if i < 4 then 1 else 2
  empty : ∀ i < 5, ∀ j < 5, ¬ D.arr i j
  goal : D.cls D.w = 2 ∧ ∀ i < 5, (D.arr i D.w ↔ i = 0) ∧ (D.arr D.w i ↔ i = 2)
  sep : ∀ i < D.n, ∀ j < D.n, D.arr i j → D.cls i ≠ D.cls j
  asymm : ∀ i < D.n, ∀ j < D.n, D.arr i j → ¬ D.arr j i
  acyc : ∀ i < D.n, ∀ j < D.n, ∀ k < D.n, 5 ≤ i →
    D.May i j → D.May j k → ¬ D.May k i
  fork : ∀ i < D.n, ∀ j < D.n, ∀ k < D.n, (5 ≤ i ∨ 5 ≤ j ∨ 5 ≤ k) →
    D.May k i → D.May k j → D.cls i ≠ D.cls j → D.arr i j ∨ D.arr j i
  cp : ∀ i < D.n, ∀ j < D.n, D.arr i j →
    (∃ k < D.n, D.arr k i ∧ D.arr k j) ∨
    (i < 5 ∧ D.Pred i (fun k => D.arr k j)) ∨ (j < 5 ∧ D.Pred j (fun k => D.arr k i))
  path : ∀ i < D.n, ∀ j < D.n, (5 ≤ i ∨ 5 ≤ j) → i ≠ j → D.cls i = D.cls j →
    (∃ k < D.n, D.arr i k ∧ D.arr k j) ∨
    (i < 5 ∧ ∀ k < 5, D.cls k ≠ D.cls i → D.arr k j) ∨
    (j < 5 ∧ D.Pred j (fun k => D.arr i k))
  incoming : ∀ i < D.n, 5 ≤ i → ∀ c, D.cls i ≠ c → ∃ k < D.n, D.cls k = c ∧ D.arr k i
  outgoing : ∀ i < D.n, 5 ≤ i → ∃ k < D.n, D.arr i k

end Diagram
end RACatalog.S2N1.RA1042
