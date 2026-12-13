/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Solution.Theory.RA79.ColourDomains

/-! # A finite colour test allowing repeated copies of a root -/

@[expose] public section
namespace RACatalog.S0N2.RA79.PageCover.Probe
open Deletion

/-- In the absence of arbitrarily many simultaneous roots, the two
copies of a root must agree if the other four tests hold. -/
def noMany5 (a b c d e : Fin 5) : Prop :=
  Red a.val → Blue b.val → Red c.val → Red d.val → e = 0

namespace Domain
variable {x y z w e : Fin 5}

theorem distinct (r : noMany5 x y z w e) (h : holds 30 e) : noRoot5 x y z w :=
  fun a b c d ↦ (show ∀ i : Fin 5, holds 30 i → i ≠ 0 by decide +kernel) e h (r a b c d)

theorem joint0 (r : noMany5 x y z w e)
    (p1 : holds 24 y) (p2 : holds 6 z) (p3 : holds 6 w) (p4 : holds 30 e) :
    holds 25 x := r0 (distinct r p4) p1 p2 p3

theorem joint1 (r : noMany5 x y z w e)
    (p0 : holds 6 x) (p2 : holds 6 z) (p3 : holds 6 w) (p4 : holds 30 e) :
    holds 7 y := r1 (distinct r p4) p0 p2 p3

theorem joint2 (r : noMany5 x y z w e)
    (p0 : holds 6 x) (p1 : holds 24 y) (p3 : holds 6 w) (p4 : holds 30 e) :
    holds 25 z := r2 (distinct r p4) p0 p1 p3

theorem joint3 (r : noMany5 x y z w e)
    (p0 : holds 6 x) (p1 : holds 24 y) (p2 : holds 6 z) (p4 : holds 30 e) :
    holds 25 w := r3 (distinct r p4) p0 p1 p2

theorem joint4 (r : noMany5 x y z w e)
    (p0 : holds 6 x) (p1 : holds 24 y) (p2 : holds 6 z) (p3 : holds 6 w) :
    holds 1 e := by
  have red : ∀ i : Fin 5, holds 6 i → Red i.val := by unfold Red; decide +kernel
  have blue : ∀ i : Fin 5, holds 24 i → Blue i.val := by decide +kernel
  rw [r (red _ p0) (blue _ p1) (red _ p2) (red _ p3)]
  decide +kernel

end Domain
end RACatalog.S0N2.RA79.PageCover.Probe
