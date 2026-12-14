/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/
module
public import Init

/-!
# Edge restrictions for the network game

Each label is an integer below five. A set of labels is encoded as a bit mask.
Given the two edges from a common point, `row` records the possible labels
between their targets, including the identity if those targets coincide.
-/
@[expose] public section

namespace RACatalog.S2N1.Network

abbrev Label := Fin 5

def converse (i : Label) : Label := if i = 3 then 4 else if i = 4 then 3 else i

def join (m : Nat) (f : Label → Nat) : Nat :=
  (if m.testBit (0 : Label).val then f 0 else 0) |||
  (if m.testBit (1 : Label).val then f 1 else 0) |||
  (if m.testBit (2 : Label).val then f 2 else 0) |||
  (if m.testBit (3 : Label).val then f 3 else 0) |||
  (if m.testBit (4 : Label).val then f 4 else 0)

theorem join_bit (m : Nat) (f : Label → Nat) (i : Label) (j : Nat)
    (h : m.testBit i.val = true) (k : (f i).testBit j = true) :
    (join m f).testBit j = true := by
  have p : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 :=
    (by decide +kernel : ∀ i : Label, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4) i
  rcases p with rfl|rfl|rfl|rfl|rfl <;>
    simp only [join,Nat.testBit_or,h,k,ite_true,Bool.or_true,Bool.true_or]

def image (row : Label → Label → Nat) (h p : Nat) := join h fun i => join p (row i)
def swap (h : Nat) := join h fun i => 2 ^ (converse i).val

/-- Cache the 32 × 32 table in one number, with one five-bit field for each
pair of masks. This keeps repeated kernel reductions to a shift and mask. -/
def fastImage (row : Label → Label → Nat) (packed : Nat) (h p : Nat) : Nat :=
  if h < 32 ∧ p < 32 then
    Nat.land 31 (Nat.shiftRight packed (Nat.mul 5 (Nat.add (Nat.mul 32 h) p)))
  else image row h p

def fastSwap (p : Nat) : Nat :=
  if p < 32 then Nat.land 31 (Nat.shiftRight 0xffbbcdeb387b9ac5a928bdab49ca30398a418820 (Nat.mul 5 p))
  else swap p

structure Rules where
  row : Label → Label → Nat
  packed : Nat
  correct : ∀ i j : Fin 32, fastImage row packed i.val j.val = image row i.val j.val
  rotate : ∀ h a b : Label, (row (converse a) (converse b)).testBit h.val = true →
    (row h a).testBit b.val = true

abbrev Rules.Legal (R : Rules) (h a b : Label) : Prop := (R.row h a).testBit b.val = true

structure Table (R : Rules) (X : Type) where
  L : X → X → Label
  turn (x y) : L y x = converse (L x y)
  triangle (x y z) : R.Legal (L x y) (L x z) (L y z)
  witness (x y) (a b : Label) : R.Legal (L x y) a b → ∃ z, L x z = a ∧ L y z = b

namespace Table
variable {R : Rules} {X : Type} (M : Table R X)

def Has (x y : X) (h : Nat) := h.testBit (M.L x y).val = true

theorem image_eq (T : Rules) (h p : Nat) : fastImage T.row T.packed h p = image T.row h p := by
  by_cases u : h < 32 ∧ p < 32
  · exact T.correct ⟨h,u.1⟩ ⟨p,u.2⟩
  · simp [fastImage, u]

theorem swap_eq (p : Nat) : fastSwap p = swap p := by
  by_cases u : p < 32
  · exact (by decide +kernel : ∀ i : Fin 32, fastSwap i.val = swap i.val) ⟨p,u⟩
  · simp [fastSwap, u]

theorem all (x y : X) : M.Has x y 31 :=
  (by decide +kernel : ∀ i : Label, (31 : Nat).testBit i.val = true) _

theorem empty (x y : X) (h : M.Has x y 0) : False :=
  (by decide +kernel : ∀ i : Label, ¬ (0 : Nat).testBit i.val = true) _ h

theorem weaken (x y : X) (p q : Nat) (e : p &&& q = p) (h : M.Has x y p) :
    M.Has x y q := by
  unfold Has at *
  exact (Bool.and_eq_true _ _).mp (by rw [← Nat.testBit_and,e]; exact h) |>.2

theorem reverse (x y : X) (p q : Nat) (e : fastSwap p = q) (h : M.Has x y p) :
    M.Has y x q := by
  subst q
  unfold Has
  rw [M.turn x y,swap_eq]
  exact join_bit _ (fun i => 2 ^ (converse i).val) (M.L x y) _ h
    (by simp)

theorem narrow (x y z : X) (h p q r : Nat) (e : (fastImage R.row R.packed h p &&& q) = r)
    (a : M.Has x y h) (b : M.Has x z p) (c : M.Has y z q) : M.Has y z r := by
  subst r
  unfold Has
  rw [image_eq, Nat.testBit_and, Bool.and_eq_true]
  exact ⟨join_bit _ (fun i => join p (R.row i)) (M.L x y) _ a
    (join_bit _ (R.row (M.L x y)) (M.L x z) _ b (M.triangle x y z)), c⟩

theorem remove (x y : X) (p q r : Nat) (e : (p &&& (31 ^^^ q)) = r)
    (a : M.Has x y p) (f : M.Has x y q → False) : M.Has x y r := by
  subst r
  have b := M.all x y
  unfold Has at *
  simp [Nat.testBit_and,Nat.testBit_xor,a,b,Bool.eq_false_iff.mpr f]

def lab (n : Nat) : Label := ⟨n % 5, Nat.mod_lt _ (by decide)⟩

theorem choose (x y : X) (h a b : Nat)
    (e : h &&& R.row (converse (lab a)) (converse (lab b)) = h) (u : M.Has x y h)
    (f : ∀ z, M.Has x z (2^(lab a).val) → M.Has y z (2^(lab b).val) → False) : False := by
  have p := M.weaken x y _ _ e u
  obtain ⟨z,v,w⟩ := M.witness x y (lab a) (lab b) (R.rotate _ _ _ p)
  exact f z (by simp [Has,v]) (by simp [Has,w])

end Table
end RACatalog.S2N1.Network
