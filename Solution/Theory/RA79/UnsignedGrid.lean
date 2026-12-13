/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Solution.Theory.RA79.EndGrid

/-! # Testing a coincidence of the two mixed targets

A row is an arbitrary probe. The ten distinguished rows are numbered so
that the first high target of low row i is high row i. W i tests a blue
return between these two rows. The extra row z is a witness obtained
from samples of high row zero and low row one.
-/

@[expose] public section
namespace RACatalog.S0N2.RA79.UnsignedEnd
open PageCover.Probe Domain

structure Grid (T : Type*) where
  P : Bool → Fin 5 → T
  W : Fin 5 → T
  z : T
  R : T → T → Fin 5
  slot : T → Bool → Bool → Fin 5
  hi : ∀ p j, holds 14 (R p (P false j))
  lo : ∀ p j, holds 22 (R p (P true j))
  mark : ∀ p (low neg : Bool) j,
    (R p (P low j) = (if neg then 2 else 1) → slot p low neg = j) ∧
    (slot p low neg = j → holds 6 (R p (P low j)))
  first : ∀ i, slot (P false i) false false = i + 1
  second : ∀ i, slot (P false i) false true = i + 2
  third : ∀ i, slot (P true i) false false = i
  separate : ∀ i j, i ≠ j →
    holds 6 (R (P true i) (P true j)) ∨ holds 6 (R (P true j) (P true i))
  inj : ∀ e i j k d, i ≠ j → slot (P e i) k d ≠ slot (P e j) k d
  edge : ∀ p e d j k b c, b = d ∨ c ≠ d →
    slot p e d = j → slot p k b ≠ slot (P e j) k c
  tr : ∀ p q t, tri5 (R p q) (R q t) (R p t) = true
  nz : ∀ i p, holds 30 (R p (W i))
  before : ∀ i p, tri5 (R p (P false i)) 3 (R p (W i)) = true
  after : ∀ i p, tri5 (R p (W i)) 3 (R p (P true i)) = true
  force : ∀ p e (d : Bool) j i, slot p e d = j →
    R (P e j) (P false i) = 3 → R (P e j) (P true i) = 4 →
    R p (W i) ≠ (if d then 2 else 1)
  red : ∀ i, tri5 1 (R (P false 0) (W i)) (R z (W i)) = true
  blue : ∀ i, tri5 3 (R (P true 1) (W i)) (R z (W i)) = true
  avoid : ∀ k b c : Bool, b = false ∨ c = true → slot z k b ≠ slot (P false 0) k c

end RACatalog.S0N2.RA79.UnsignedEnd
