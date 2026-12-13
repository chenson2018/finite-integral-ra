/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Solution.Theory.RA79.LateWindow
public import Solution.Theory.RA79.ClauseRules

/-!
# Retaining chosen targets and middles after an ordinary sample
-/

@[expose] public section
namespace RACatalog.S0N2.RA79.PairSamples
open Filter Deletion
variable {X : Type*} {M : code.Rep X} {P H L W U V : Ultrafilter X} {b d : ℕ}
  {F : List (Ultrafilter X)}

structure Retained (M : code.Rep X) (H L W P U V : Ultrafilter X) (b d : ℕ)
    (F : List (Ultrafilter X)) : Prop where
  target : AtEnd M (7 - b) U
  free : Escapes V
  sign : first M P U = d
  mark : first M P V = b
  side : Joint M V U b
  oldP : ∀ T ∈ F, first M P T = first M H T
  oldU : ∀ T ∈ F, first M U T = first M L T
  oldV : ∀ T ∈ F, first M V T = first M W T

theorem Conditional.retain (a : Conditional M H L W b d) (F : List (Ultrafilter X)) :
    ∀ᶠ x in H, ∃ U V, Retained M H L W (pure x) U V b d F := by
  classical
  apply (a.late F.toFinset).mono
  rintro x ⟨Q,T,u,v,p,q,j,m⟩
  refine ⟨Q,T,u,v,p,q,j,?_,?_,?_⟩
  · exact fun _ h ↦ (m _ (List.mem_toFinset.mpr h)).1
  · exact fun _ h ↦ (m _ (List.mem_toFinset.mpr h)).2.1
  exact fun _ h ↦ (m _ (List.mem_toFinset.mpr h)).2.2

theorem Retained.window (a : Retained M H L W P U V b d F) (k : Blue b) :
    Window M V b := lateWindow k a.target a.mark a.side

theorem Retained.backTarget {a : ℕ} (t : Retained M H L W P U V (7 - a) d F)
    (k : Blue a) : AtEnd M a U := by
  have u := t.target
  rwa [bd k] at u

theorem Retained.backSide {a : ℕ} (t : Retained M H L W P U V (7 - a) d F)
    (k : Blue a) : Joint M U V a := by
  have u := t.side.revBlue (br k)
  rwa [bd k] at u

theorem Retained.backWindow {a : ℕ} (t : Retained M H L W P U V (7 - a) d F)
    (k : Blue a) : Window M V a := by
  have u := (t.window (br k)).flip (br k)
  rwa [bd k] at u

theorem Rules.agree (d : ℕ) {i j : ℕ} (e : i = j) : j = d → i ≠ d → False :=
  fun a n ↦ n (e.trans a)

theorem Rules.splitRed {i : ℕ} (r : Red d) (a : Red i) : i ≠ d → i ≠ 3 - d → False := by
  unfold Red at a r
  omega

theorem Joint.cyclicWitness (j : Joint M P H d) (r : Red d) :
    ∃ R, ∀ T, code.cyc (3 - d) (first M R T) (first M P T) = true ∧
      code.cyc d (first M R T) (first M H T) = true := by
  apply j.witnessRowOfLegal
  all_goals rcases r with rfl|rfl <;> decide

end RACatalog.S0N2.RA79.PairSamples
