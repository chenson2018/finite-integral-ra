/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Mathlib.Order.Filter.AtTopBot.Finset
public import Mathlib.Order.Filter.Ultrafilter.Basic
public import Solution.Theory.RA79.Separator

/-! # Iterated labels of finite-test samples -/

@[expose] public section
namespace RACatalog.S0N2.RA79.PageCover
open Filter
variable {X : Type*} {M : code.Rep X}

/-- A choice of a point for each finite set of tests. We also allow
auxiliary points, such as the middle of a red path, which need not
escape finite sets. -/
structure Probe (M : code.Rep X) where
  val : Finset X → X

namespace Probe
noncomputable section
variable {s t u : Probe M} {P Q : X → Prop} {b d : ℕ}

def U (X : Type*) := Ultrafilter.of (atTop : Filter (Finset X))

theorem large (F : Finset X) : ∀ᶠ i in U X, F ⊆ i :=
  (eventually_ge_atTop F).filter_mono (Ultrafilter.of_le _)

theorem existsLabel (s t : Probe M) :
    ∃ d : Fin 5, ∀ᶠ i in U X, ∀ᶠ j in U X, M.L (s.val i) (t.val j) = d.val := by
  apply Ultrafilter.eventually_exists_iff.mp
  exact Eventually.of_forall fun i ↦ Ultrafilter.eventually_exists_iff.mp
    (Eventually.of_forall fun j ↦ ⟨⟨_,M.lt _ _⟩,rfl⟩)

def L (s t : Probe M) := (existsLabel s t).choose.val

theorem labels (s t : Probe M) : ∀ᶠ i in U X, ∀ᶠ j in U X, M.L (s.val i) (t.val j) = s.L t :=
  (existsLabel s t).choose_spec

end
end Probe
end RACatalog.S0N2.RA79.PageCover
