/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import Solution.Theory.RA79.Returns

/-! # Fourth-point extensions of ordered triangles in 79₈₃ -/

@[expose] public section

namespace RACatalog.S0N2.RA79

variable {X : Type*} (M : code.Rep X)

/-- A fourth point with given labels over one triangle can be transferred
to every triangle of that same ordered type. -/
def Transfers (a b c : ℕ) :=
  ∀ x y z u v w p : X, M.L x y = a → M.L x z = b → M.L y z = c →
    M.L u v = a → M.L u w = b → M.L v w = c →
    ∃ q, M.L x q = M.L u p ∧ M.L y q = M.L v p ∧ M.L z q = M.L w p

end RACatalog.S0N2.RA79
