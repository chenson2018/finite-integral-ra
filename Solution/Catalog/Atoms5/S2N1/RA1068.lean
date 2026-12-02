/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Catalog.Atoms5.S2N1.RA1068
public import Solution.Theory.Distinct
public import Solution.Theory.FastRefinement

/-!
# The integral relation algebra $1068_{1316}$ is representable
-/

@[expose] public section

namespace RACatalog.S2N1

open Cslib.RelationAlgebra IntegralAtom

/-- The mask of the cycles of `ra1068`, which is the least labelling of its isomorphism
class. -/
theorem mask_ra1068 :
    IsoClass.HasLeastMask (s := 2) (n := 1)
      [31, 62, 93, 94, 37, 56, 43, 83, 68, 88, 81, 87, 91, 92, 38, 58]
      ⟦⟨_, (inferInstance : LawfulAtomStructure ra1068)⟩⟧ 0x1efebd0ffb5e46b43e13dee6c5041041 :=
  ⟨⟨_, _, rfl, by decide +kernel⟩, by decide +kernel⟩

/-- The local strategy of $1068_{1316}$: entry `a * k + b` of list `c` is `[]` unless `(a, b)` is a
pair of diversity atoms whose product contains `c`, and is otherwise the number (`FastRef.words`)
whose base 16 digit `p * k + q` is the label of the edge from a new point witnessing `(a, b)` to a
point reached by `p` and left by `q`. -/
def ra1068Strategy : List (List (List ℕ)) :=
  [[[], [], [], [], [], [], [0x2000000000000, 0x30003000], [], [], [], [], [], [0x3000000,
    0x30003000], [], [], [], [], [], [], [0x3000001000000, 0x30000000], [], [], [],
    [0x3000001000000, 0x3000], []],
   [[], [], [], [], [], [], [0x222001100000000, 0x333303333], [], [0x223001001000000,
    0x333303333], [0x223000101000000, 0x333303333], [], [], [0x110003303000000, 0x331303313],
    [0x101003303000000, 0x333103331], [0x11003303000000, 0x333103331], [], [0x333001101000000,
    0x333303330], [0x331001103000000, 0x331303303], [0x333001101000000, 0x333303033],
    [0x333001101000000, 0x333300333], [], [0x333001101000000, 0x333003333], [0x331001103000000,
    0x330303313], [0x333001101000000, 0x303303333], [0x333001101000000, 0x33303333]],
   [[], [], [], [], [], [], [], [0x201100000000, 0x330303303], [0x201010000000, 0x330303303],
    [0x200110000000, 0x330303303], [], [0x3320000000, 0x330103301], [], [], [], [],
    [0x103320000000, 0x330103300], [], [0x301110000000, 0x330303003], [0x301110000000,
    0x330300303], [], [0x103320000000, 0x330003301], [], [0x301110000000, 0x300303303],
    [0x301110000000, 0x30303303]],
   [[], [], [], [], [], [], [0x220301130000000, 0x333303333], [0x330201103000000, 0x331303313],
    [0x220201011000000, 0x333303333], [0x220200111000000, 0x333303333], [], [0x110003323000000,
    0x333103331], [], [0x100103333000000, 0x333103331], [0x10103333000000, 0x333103331], [],
    [0x330103321000000, 0x332103320], [0x330301113000000, 0x331303303], [0x330301111000000,
    0x333303033], [0x330301111000000, 0x333300333], [], [0x330103321000000, 0x332003321],
    [0x330301113000000, 0x330303313], [0x330301111000000, 0x303303333], [0x330301111000000,
    0x33303333]],
   [[], [], [], [], [], [], [0x220301130000000, 0x333303333], [0x330201103000000, 0x331303313],
    [0x220201011000000, 0x333303333], [0x220200111000000, 0x333303333], [], [0x110003323000000,
    0x333103331], [], [0x100103333000000, 0x333103331], [0x10103333000000, 0x333103331], [],
    [0x330103321000000, 0x332103320], [0x330301113000000, 0x331303303], [0x330301111000000,
    0x333303033], [0x330301111000000, 0x333300333], [], [0x330103321000000, 0x332003321],
    [0x330301113000000, 0x330303313], [0x330301111000000, 0x303303333], [0x330301111000000,
    0x33303333]]]

/-- The algebra $1068_{1316}$ is representable: the table is a local strategy, which gives a
representation on a countable set. -/
theorem representable_ra1068 : Representable (ComplexAlgebra ra1068) :=
  IntegralAtom.representable_of_fastStrategy [0, 1, 2, 4, 3]
    (FastRef.words [0x3e13dee6c5041041, 0x1efebd0ffb5e46b4])
    ra1068Strategy (by decide +kernel) (by decide +kernel) (FastRef.allParts (by decide +kernel))

end RACatalog.S2N1
