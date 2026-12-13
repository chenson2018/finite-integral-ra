/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Solution.Theory.RA79.SilentPairs

/-!
# A red and a blue witness at two return middles

Use two joint blue sides with a common high marginal. A single
mixed-colour witness rules out a prescribed pattern at the middles.
-/

@[expose] public section
namespace RACatalog.S0N2.RA79.PairSamples
open Filter Deletion
variable {X : Type*} {M : code.Rep X} {a b : ℕ} {H N K W V Z : Ultrafilter X}

private theorem betweenMarks (k : Blue b) (hi : AtEnd M b H) (free : Escapes W)
    (leg : Joint M H W b) (step : Joint M K Z b)
    (above : first M K W = 7 - b) (miss : ¬ Red (first M Z H)) :
    Red (first M Z W) := by
  have p := leg.before Z
  have q := step.after W
  rw [(hi.colour Z).resolve_left miss] at p
  rw [above] at q
  have u := rangeFirst free M Z
  have ne : first M Z W ≠ 3 ∧ first M Z W ≠ 4 := by
    constructor <;> intro e <;> rw [e] at p q <;> rcases k with rfl|rfl <;> contradiction
  unfold Red
  omega

theorem twoMiddles (k : Blue b) (r : Red a) (hi : AtEnd M b H)
    (fw : Escapes W) (fv : Escapes V) (hw : Joint M H W b) (hv : Joint M H V b)
    (kw : first M K W = 7 - b) (kv : first M K V = 7 - b)
    (nh : first M N H = a) (nv : first M N V = 3 - a) :
    first M W V ≠ a := by
  have d := triangle M N K V
  rw [kv,nv] at d
  have lt : first M N K < 5 := (choice M N K).choose.isLt
  have nz : first M N K ≠ 0 := by
    intro e
    rw [e] at d
    rcases k with rfl|rfl <;> rcases r with rfl|rfl <;> contradiction
  have ok : code.cyc a (code.conv b) (first M N K) = true := by
    have f : first M N K = 1 ∨ first M N K = 2 ∨ first M N K = 3 ∨ first M N K = 4 := by omega
    rcases f with e|e|e|e <;> rw [e] <;> rcases k with rfl|rfl <;>
      rcases r with rfl|rfl <;> decide
  obtain ⟨Z,p,q⟩ := (separate M N K).witness (a := a) (b := b)
    (by change a < 5; unfold Red at r; omega)
    (by change b < 5; unfold Blue at k; omega) ok
  have miss : ¬ Red (first M Z H) := by
    have t := p.after H
    rw [nh] at t
    rintro (e|e) <;> rw [e] at t <;> rcases r with rfl|rfl <;> contradiction
  have w := betweenMarks k hi fw hw q kw miss
  have v := betweenMarks k hi fv hv q kv miss
  intro e
  have t := p.after V
  have u := triangle M Z W V
  rw [nv] at t
  rw [e] at u
  rcases w with f|f <;> rw [f] at u <;> rcases v with g|g <;> rw [g] at t u <;>
    rcases r with rfl|rfl <;> contradiction

end RACatalog.S0N2.RA79.PairSamples
