/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Solution.Theory.RA79.FiveColours

/-! # Kernel checking of finite colour exclusions

The five low bits of a natural number specify a set of colours.
All operations on these sets are justified by proofs on five colours.
-/

@[expose] public section
namespace RACatalog.S0N2.RA79.PageCover.Probe.Domain
open Deletion
variable {x y z w : Fin 5} {a b c : ℕ}

abbrev holds (a : ℕ) (x : Fin 5) := a.testBit x.val = true

theorem top (x : Fin 5) : holds 31 x := by revert x; decide +kernel
theorem empty (p : holds 0 x) : False := by revert x; decide +kernel

theorem meet (c : ℕ) (p : holds a x) (q : holds b x) (h : a &&& b = c) : holds c x := by
  rw [← h,holds,Nat.testBit_and]
  exact Bool.and_eq_true_iff.mpr ⟨p,q⟩

theorem turn (b : ℕ) (p : holds a x) (h : ∀ t : Fin 5, holds a t → holds b (inv5 t)) :
    holds b (inv5 x) := h _ p

theorem turnBack (b : ℕ) (p : holds a (inv5 x))
    (h : ∀ t : Fin 5, holds a t → holds b (inv5 t)) : holds b x := by
  simpa only [inv5_inv5] using turn b p h

theorem left (r : tri5 x y z = true) : tri5 z (inv5 y) x = true := by
  revert x y z; decide +kernel

theorem right (r : tri5 x y z = true) : tri5 (inv5 x) z y = true := by
  revert x y z; decide +kernel

abbrev permits (a b c : ℕ) := ∀ i j k : Fin 5,
  holds a i → holds b j → tri5 i j k = true → holds c k

theorem chain (p : permits a b c) (r : tri5 x y z = true) (s : holds a x) (t : holds b y) :
    holds c z := p x y z s t r

theorem r0 (r : noRoot5 x y z w) (u : holds 24 y) (v : holds 6 z) (t : holds 6 w) :
    holds 25 x := by revert x y z w; unfold noRoot5 Red; decide +kernel
theorem r1 (r : noRoot5 x y z w) (u : holds 6 x) (v : holds 6 z) (t : holds 6 w) :
    holds 7 y := by revert x y z w; unfold noRoot5 Red; decide +kernel
theorem r2 (r : noRoot5 x y z w) (u : holds 6 x) (v : holds 24 y) (t : holds 6 w) :
    holds 25 z := by revert x y z w; unfold noRoot5 Red; decide +kernel
theorem r3 (r : noRoot5 x y z w) (u : holds 6 x) (v : holds 24 y) (t : holds 6 z) :
    holds 25 w := by revert x y z w; unfold noRoot5 Red; decide +kernel

theorem widen (b : ℕ) (p : holds a x) (h : ∀ i : Fin 5, holds a i → holds b i) :
    holds b x := h _ p

theorem split (p : holds a x)
    (h0 : a.testBit 0 = true → holds 1 x → False)
    (h1 : a.testBit 1 = true → holds 2 x → False)
    (h2 : a.testBit 2 = true → holds 4 x → False)
    (h3 : a.testBit 3 = true → holds 8 x → False)
    (h4 : a.testBit 4 = true → holds 16 x → False) : False := by
  rcases (show ∀ i : Fin 5, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 by decide +kernel) x with
    rfl|rfl|rfl|rfl|rfl
  · exact h0 p (by decide +kernel)
  · exact h1 p (by decide +kernel)
  · exact h2 p (by decide +kernel)
  · exact h3 p (by decide +kernel)
  · exact h4 p (by decide +kernel)

end RACatalog.S0N2.RA79.PageCover.Probe.Domain
