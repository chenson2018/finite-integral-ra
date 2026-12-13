/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Solution.Theory.RA79.ChainExtension

/-! # Pulling finite configurations back from an ultrapower -/

@[expose] public section
namespace RACatalog.S0N2.RA79
open Filter
variable {X Y Z I : Type*} {M : code.Rep X} {R : code.Rep Y} {S : code.Rep Z}

/-- Every finite label matrix in R occurs in M. The label 0 records equality. -/
def FiniteCopies (M : code.Rep X) (R : code.Rep Y) :=
  ∀ F : Finset Y, ∃ g : Y → X, ∀ y ∈ F, ∀ z ∈ F, M.L (g y) (g z) = R.L y z

theorem FiniteCopies.refl : FiniteCopies M M :=
  fun _ ↦ ⟨id,fun _ _ _ _ ↦ rfl⟩

theorem FiniteCopies.trans (h : FiniteCopies M R) (k : FiniteCopies R S) :
    FiniteCopies M S := by
  classical
  intro F
  obtain ⟨f,u⟩ := k F
  obtain ⟨g,v⟩ := h (F.image f)
  exact ⟨g ∘ f,fun y a z b ↦
    (v _ (Finset.mem_image_of_mem _ a) _ (Finset.mem_image_of_mem _ b)).trans (u y a z b)⟩

theorem Extension.copies (M : code.Rep X) (V : Ultrafilter I) :
    FiniteCopies M (Extension.rep M V) := by
  intro F
  have get (y : Germ (V : Filter I) X) : ∃ f : I → X, Germ.ofFun f = y := by
    induction y using Germ.inductionOn with
    | _ f => exact ⟨f,rfl⟩
  choose f eq using get
  have good (y z) : ∀ᶠ i in V, M.L (f y i) (f z i) = (Extension.rep M V).L y z := by
    apply (Extension.labels M V (f y) (f z)).mono
    intro i a
    exact a.trans (congrArg₂ (Extension.rep M V).L (eq y) (eq z))
  obtain ⟨i,a⟩ := ((eventually_all_finset F).mpr fun y _ ↦
    (eventually_all_finset F).mpr fun z _ ↦ good y z).exists
  exact ⟨fun y ↦ f y i,a⟩

end RACatalog.S0N2.RA79
