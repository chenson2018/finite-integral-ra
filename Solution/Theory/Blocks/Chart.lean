/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/
module

public import Catalog.Atoms5.S2N1.RA1020
public import Catalog.Atoms5.S2N1.RA1041
public import Solution.Theory.Blocks.Frame

/-!
# The blocks of a representation of 1020 or 1041

The union of the identity and the second symmetric diversity atom is
an equivalence relation. Between its blocks the colours are a, r and
the converse of r, encoded by 0, 1 and 2 respectively.
-/

@[expose] public section

namespace RACatalog.S2N1.Blocks
open Cslib.RelationAlgebra IntegralAtom Many

/-- A representation viewed as a coloured complete multipartite graph. -/
structure Chart (X : Type) (F : Table := ok) where
  block : X → Set X
  col : X → X → Hue
  reverse : ∀ x y, block x ≠ block y → col y x = -col x y
  legal : ∀ x y z, block x ≠ block y → block x ≠ block z → block y ≠ block z →
    F (col x y) (col y z) (col x z)
  cross : ∀ x y h a, block x ≠ block y → F (col x y) h a →
    ∃ z, block x ≠ block z ∧ block y ≠ block z ∧ col y z = h ∧ col x z = a
  internal : ∀ x y a b, block x = block y → x ≠ y →
    ∃ z, block x ≠ block z ∧ col x z = a ∧ col y z = b
  across : ∀ x y h, block x ≠ block y → ∃ z, block z = block y ∧ col x z = h
  three : ∀ x, ∃ y z, block x = block y ∧ block x = block z ∧ x ≠ y ∧ x ≠ z ∧ y ≠ z

/-- The restriction of the cycle table of 1020 to edges between blocks. -/
def plain (a b c : Hue) : Bool :=
  (0x7cf7aef : ℕ).testBit (9 * a.val + 3 * b.val + c.val)

namespace Encoding

/-- The cycle code of the algebra before any renaming of the colours.
For 1041 the three-block chart needs a colour shift, for 1020 it does not. -/
def C (shift : Bool) : CycleCode where
  k := 5
  conv := convCode 2
  mask := if shift then
    (⟨_, cycleCodeSound _⟩ : (c : CycleCode) × c.Sound ra1041).1.mask
  else
    (⟨_, cycleCodeSound _⟩ : (c : CycleCode) × c.Sound ra1020).1.mask

def sound1020 : (C false).Sound ra1020 :=
  (⟨_, cycleCodeSound _⟩ : (c : CycleCode) × c.Sound ra1020).2

def sound1041 : (C true).Sound ra1041 :=
  (⟨_, cycleCodeSound _⟩ : (c : CycleCode) × c.Sound ra1041).2

theorem law {shift : Bool} : (C shift).Lawful := by
  cases shift
  · exact sound1020.lawful
  · exact sound1041.lawful

def allowed (shift : Bool) : Table := if shift then ok else plain

variable {X : Type} {shift : Bool} (M : (C shift).Rep X)

def same (x y : X) := M.L x y = 0 ∨ M.L x y = 2

theorem sameSymm {x y : X} (h : same M x y) : same M y x := by
  unfold same
  rw [M.L_conv (law (shift := shift)) x y]
  rcases h with h | h
  · rw [h]; exact .inl rfl
  · rw [h]; exact .inr rfl

theorem sameTrans {x y z : X} (h : same M x y) (g : same M y z) : same M x z := by
  rcases h with h | h
  · rwa [(M.eq_zero_iff x y).mp h]
  rcases g with g | g
  · rw [← (M.eq_zero_iff y z).mp g]; exact .inr h
  have t := M.cyc x z y
  rw [h, g] at t
  exact (by cases shift <;> decide +kernel :
    ∀ a : Fin 5, (C shift).cyc 2 2 a → a.val = 0 ∨ a.val = 2)
    ⟨M.L x z, M.lt x z⟩ t

def cls (x : X) : Set X := {y | same M x y}

theorem cls_iff {x y : X} : cls M x = cls M y ↔ same M x y := by
  constructor
  · intro h
    change y ∈ cls M x
    rw [h]
    exact Or.inl (M.L_self y)
  · intro h
    ext z
    exact ⟨sameTrans M (sameSymm M h), sameTrans M h⟩

def code (h : Hue) : ℕ := if h = 0 then 1 else h.val + 2

def colour (x y : X) : Hue := if M.L x y = 3 then 1 else if M.L x y = 4 then 2 else 0

theorem lt (h : Hue) : code h < 5 :=
  (by decide +kernel : ∀ i : Hue, code i < 5) h

theorem decode {x y : X} (h : cls M x ≠ cls M y) : M.L x y = code (colour M x y) := by
  have n : ¬ same M x y := mt (cls_iff M).mpr h
  have b : M.L x y < 5 := M.lt x y
  unfold same at n
  unfold colour
  split
  · assumption
  split
  · assumption
  change M.L x y = 1
  omega

theorem of_code {x y : X} {h : Hue} (e : M.L x y = code h) :
    cls M x ≠ cls M y ∧ colour M x y = h := by
  rw [Ne, cls_iff]
  unfold same colour
  rw [e]
  exact (by decide +kernel : ∀ a : Hue, ¬ (code a = 0 ∨ code a = 2) ∧
    (if code a = 3 then (1 : Hue) else if code a = 4 then 2 else 0) = a) h

theorem turn {x y : X} {h : Hue} (e : M.L y x = (C shift).conv (code h)) :
    M.L x y = code h := by
  rw [M.L_conv (law (shift := shift)) y x, e, (law (shift := shift)).conv_conv (lt h)]

theorem table (a b c : Hue) : (C shift).cyc (code a) (code b) (code c) = allowed shift a b c :=
  (by cases shift <;> decide +kernel :
    ∀ i j k : Hue, (C shift).cyc (code i) (code j) (code k) = allowed shift i j k) a b c

def chart : Chart X (allowed shift) where
  block := cls M
  col := colour M
  reverse x y h := by
    apply (of_code M (h := -colour M x y) _).2
    rw [M.L_conv (law (shift := shift)) x y, decode M h]
    exact (by decide +kernel : ∀ a : Hue, (C false).conv (code a) = code (-a)) _
  legal x y z xy xz yz := by
    have t := M.cyc x z y
    rwa [decode M xy, decode M yz, decode M xz, table] at t
  cross x y h a xy t := by
    have f : (C shift).cyc (code a) ((C shift).conv (code h)) (M.L x y) := by
      rw [decode M xy]
      exact (law (shift := shift)).cyc_right (lt _) (lt h) (lt a) (by rwa [table])
    obtain ⟨z, u, v⟩ := M.wit x y _ _ (lt a) ((law (shift := shift)).conv_lt (lt h)) f
    exact ⟨z, (of_code M u).1, (of_code M (turn M v)).1,
      (of_code M (turn M v)).2, (of_code M u).2⟩
  internal x y a b xy ne := by
    have t := ((cls_iff M).mp xy).resolve_left (mt (M.eq_zero_iff x y).mp ne)
    have f : (C shift).cyc (code a) ((C shift).conv (code b)) (M.L x y) := by
      rw [t]
      exact (by cases shift <;> decide +kernel :
        ∀ i j : Hue, (C shift).cyc (code i) ((C shift).conv (code j)) 2) a b
    obtain ⟨z, u, v⟩ := M.wit x y _ _ (lt a) ((law (shift := shift)).conv_lt (lt b)) f
    exact ⟨z, (of_code M u).1, (of_code M u).2, (of_code M (turn M v)).2⟩
  across x y h xy := by
    have f : (C shift).cyc (code h) 2 (M.L x y) := by
      rw [decode M xy]
      exact (by cases shift <;> decide +kernel :
        ∀ i j : Hue, (C shift).cyc (code i) 2 (code j)) h _
    obtain ⟨z, u, v⟩ := M.wit x y _ _ (lt h) (by exact (by decide : 2 < 5)) f
    exact ⟨z, (cls_iff M).mpr (.inr v), (of_code M u).2⟩
  three x := by
    have l : 2 < (C shift).k := by exact (by decide : 2 < 5)
    obtain ⟨y, u, _⟩ := M.wit x x 2 2 l l (by rw [M.L_self]; cases shift <;> decide +kernel)
    obtain ⟨z, v, w⟩ := M.wit x y 2 2 l l (by rw [u]; cases shift <;> decide +kernel)
    have ne {s t : X} (h : M.L s t = 2) : s ≠ t :=
      fun e => (by decide : (0 : ℕ) ≠ 2) (((M.eq_zero_iff s t).mpr e).symm.trans h)
    exact ⟨y, z, (cls_iff M).mpr (.inr u), (cls_iff M).mpr (.inr v), ne u, ne v, (ne w).symm⟩

end Encoding
end RACatalog.S2N1.Blocks
