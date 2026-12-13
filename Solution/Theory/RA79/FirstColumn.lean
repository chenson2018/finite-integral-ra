/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Solution.Theory.RA79.MixedChain

/-! # A limiting column on the first side of an asymmetric pair -/

@[expose] public section
namespace RACatalog.S0N2.RA79
open Deletion Filter PageCover
variable {X : Type*} {M : code.Rep X} {A B : X → Prop} {b c : ℕ}

/-- A first-side sample inside B, with all old labels prescribed and
with the same comparison c to subsequent samples of this column. -/
def FirstColumn (M : code.Rep X) (A B : X → Prop) (f : X → ℕ) (c : ℕ) :=
  Samples M A B (fun F x ↦ f x = c ∧ ∀ t ∈ F, M.L t x = f t)

theorem PageCover.From.firstColumn (a : From M A B) : ∃ f c, FirstColumn M A B f c := by
  classical
  choose x o h t using a
  let U := Ultrafilter.of (atTop : Filter (Finset X))
  let f (z : X) := Extension.label M U (Germ.ofFun fun _ ↦ z) (Germ.ofFun x)
  have eq (F : Finset X) : ∀ᶠ G in U, ∀ z ∈ F, M.L z (x G) = f z :=
    (eventually_all_finset F).mpr fun z _ ↦ Extension.labels M U _ _
  have fin (z : X) : f z < 5 := (Extension.rep M U).lt (Germ.ofFun fun _ ↦ z) (Germ.ofFun x)
  have k : ∀ᶠ G in U, ∃ c : Fin 5, f (x G) = c.val :=
    Eventually.of_forall fun G ↦ ⟨⟨_,fin _⟩,rfl⟩
  obtain ⟨c,r⟩ := Ultrafilter.eventually_exists_iff.mp k
  refine ⟨f,c.val,fun F ↦ ?_⟩
  have mem := (eventually_ge_atTop F).filter_mono (Ultrafilter.of_le (atTop : Filter (Finset X)))
  obtain ⟨G,u,v,w⟩ := (mem.and (r.and (eq F))).exists
  exact ⟨x G,fun m ↦ o G (u m),h G,fun z m ↦ t G z (u m),v,w⟩

end RACatalog.S0N2.RA79
