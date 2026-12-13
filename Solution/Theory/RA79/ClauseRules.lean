/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Solution.Theory.RA79.SampleRules
public import Solution.Theory.RA79.SilentPairs
public import Solution.Theory.RA79.SampleWitness

/-!
# Clauses for certifying contradictions on arrays of probes

The two colours can each be reversed independently. The variables
b and d stand for the positive blue and positive red labels in a test.
-/

@[expose] public section
namespace RACatalog.S0N2.RA79.PairSamples.Rules
open Filter Deletion
variable {X : Type*} {M : code.Rep X} {b d i j u v x y z : ℕ}
  {P Q H L W : Ultrafilter X}

theorem unitEq (p : x = y) : x ≠ y → False := fun n ↦ n p

theorem leftRev (n : code.cyc i j u = false) (t : code.cyc i y z = true) :
    z = u → y = j → False := by
  rintro rfl rfl
  rw [n] at t
  contradiction

theorem cases4 (k : Blue b) (r : Red d) (M : code.Rep X) (P : Ultrafilter X)
    (f : Escapes Q) :
    (first M P Q ≠ d) → (first M P Q ≠ 3 - d) →
    (first M P Q ≠ b) → (first M P Q ≠ 7 - b) → False := by
  have t := rangeFirst f M P
  unfold Blue at k
  unfold Red at r
  omega

theorem unique (x : ℕ) (n : i ≠ j) : x = i → x = j → False :=
  fun p q ↦ n (p.symm.trans q)

theorem endMark (k : Blue b) (P : Ultrafilter X) (h : AtEnd M b Q) :
    first M P Q = 7 - b → False := by
  have t := h.colour P
  unfold Blue at k
  unfold Red at t
  omega

theorem endBack (k : Blue b) (P : Ultrafilter X) (h : AtEnd M (7 - b) Q) :
    first M P Q = b → False := by
  have t := h.colour P
  unfold Blue at k
  unfold Red at t
  omega

theorem diagonal (k : Blue b) (M : code.Rep X) (f : Escapes P) :
    first M P P ≠ b → first M P P ≠ 7 - b → False := by
  have n := noSelf M P
  have t := rangeFirst f M P
  unfold Blue at k
  unfold Red at n
  omega

theorem forbid (n : code.cyc i j u = false) (t : code.cyc x y z = true) :
    x = i → y = j → z = u → False := by
  rintro rfl rfl rfl
  rw [n] at t
  contradiction

theorem left (n : code.cyc i j u = false) (t : code.cyc i y z = true) :
    y = j → z = u → False := forbid n t rfl

theorem mid (n : code.cyc i j u = false) (t : code.cyc x j z = true) :
    x = i → z = u → False := fun a ↦ forbid n t a rfl

theorem markUp (k : Blue b) (r : Red d) (P : Ultrafilter X)
    (w : Window M W b) (h : AtEnd M b Q) :
    first M P W = d → first M P Q = d → first M Q W ≠ 7 - b → False :=
  fun a c n ↦ n (w.mark k r h a c)

theorem markDown (k : Blue b) (r : Red d) (P : Ultrafilter X)
    (w : Window M W b) (h : AtEnd M (7 - b) Q) :
    first M P W = d → first M P Q = d → first M Q W ≠ b → False :=
  fun a c n ↦ n (((w.flip k).mark (br k) r h a c).trans (bd k))

theorem childUp (w : Window M W b) (m : Mixed M P Q H b d) :
    first M P W = d → first M Q W ≠ b → False := fun a n ↦ n (w.child m a)

theorem childDown (k : Blue b) (w : Window M W b) (m : Mixed M P Q H (7 - b) d) :
    first M P W = d → first M Q W ≠ 7 - b → False :=
  fun a n ↦ n ((w.flip k).child m a)

theorem over (r : Red d) (g : CoversRows M H L W) (P Q : Ultrafilter X) :
    first M P H = d → first M P W = 3 - d → first M Q L = 3 - d →
    first M Q W = d → first M P Q ≠ d → False :=
  fun a c e f n ↦ n (g.forced r a c e f (separate M P Q))

theorem overBack (r : Red d) (g : CoversRows M H L W) (P Q : Ultrafilter X) :
    first M P H = 3 - d → first M P W = d → first M Q L = d →
    first M Q W = 3 - d → first M P Q ≠ 3 - d → False := by
  have h := over (rr r) g P Q
  rwa [rd r] at h

theorem neqR (_r : Red d) : d ≠ 3 - d := by unfold Red at _r; omega
theorem neqB (_k : Blue b) : b ≠ 7 - b := by unfold Blue at _k; omega

theorem bad0 (r : Red d) : code.cyc d d d = false := by
  rcases r with rfl|rfl <;> decide

theorem bad1 (r : Red d) : code.cyc d (3-d) d = false := by
  rcases r with rfl|rfl <;> decide

theorem bad2 (r : Red d) : code.cyc d (3-d) (3-d) = false := by
  rcases r with rfl|rfl <;> decide

theorem bad3 (r : Red d) : code.cyc (3-d) d d = false := by
  rcases r with rfl|rfl <;> decide

theorem bad4 (r : Red d) : code.cyc (3-d) d (3-d) = false := by
  rcases r with rfl|rfl <;> decide

theorem bad5 (r : Red d) : code.cyc (3-d) (3-d) (3-d) = false := bad0 (rr r)

theorem bad6 (k : Blue b) : code.cyc b b (7-b) = false := by
  rcases k with rfl|rfl <;> decide

theorem bad7 (k : Blue b) : code.cyc (7-b) (7-b) b = false := by
  rcases k with rfl|rfl <;> decide

end RACatalog.S0N2.RA79.PairSamples.Rules
