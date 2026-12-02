/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Catalog.Atoms5.S0N2.RA0020
public import Solution.Theory.Distinct
public import Solution.Theory.FastRefinement

/-!
# The integral relation algebra $20_{83}$ is representable
-/

@[expose] public section

namespace RACatalog.S0N2

open Cslib.RelationAlgebra IntegralAtom

/-- The mask of the cycles of `ra20`, which is the least labelling of its isomorphism
class. -/
theorem mask_ra20 :
    IsoClass.HasLeastMask (s := 0) (n := 2)
      [31, 93, 32, 94, 33, 34, 91, 92, 81, 41, 43, 83]
      ⟦⟨_, (inferInstance : LawfulAtomStructure ra20)⟩⟧ 0x14c9950caa8641a8ac9146cd05041041 :=
  ⟨⟨_, _, rfl, by decide +kernel⟩, by decide +kernel⟩

/-- The local strategy of $20_{83}$: entry `a * k + b` of list `c` is `[]` unless `(a, b)` is a pair
of diversity atoms whose product contains `c`, and is otherwise the number (`FastRef.words`) whose
base 16 digit `p * k + q` is the label of the edge from a new point witnessing `(a, b)` to a point
reached by `p` and left by `q`. -/
def ra20Strategy : List (List (List ℕ)) :=
  [[[], [], [], [], [], [], [], [0x100000000000, 0x20004000], [], [], [], [0x20000000,
    0x30001000], [], [], [], [], [], [], [], [0x200010000000, 0x40000000], [], [], [],
    [0x200010000000, 0x3000], []],
   [[], [], [], [], [], [], [], [], [0x101003000000000, 0x2200404], [0x301000400000000,
    0x1200402], [], [], [0x400002200000000, 0x3300101], [], [0x3004200000000, 0x3100201], [],
    [0x202001100000000, 0x4400300], [], [0x102001300000000, 0x2400004], [], [],
    [0x202001100000000, 0x4000303], [0x204002100000000, 0x300103], [], []],
   [[], [], [], [], [], [], [0x110000300000000, 0x202000044], [], [0x130000004000000,
    0x102000024], [], [], [], [], [0x300000402000000, 0x301000012], [0x40000202000000,
    0x303000011], [], [0x210000103000000, 0x204000040], [0x220000101000000, 0x404000003], [],
    [], [], [], [0x220000101000000, 0x400000033], [], [0x420000201000000, 0x3000031]],
   [[], [], [], [], [], [], [], [0x3104000000000, 0x20104200], [], [0x1100030000000,
    0x20204400], [], [0x4002020000000, 0x30301100], [0x302040000000, 0x10302100], [], [], [],
    [], [], [0x2201010000000, 0x40403000], [0x1203010000000, 0x40200400], [], [0x2401020000000,
    0x30001300], [], [0x2201010000000, 0x403300], []],
   [[], [], [], [], [], [], [0x10300040000000, 0x210002040], [0x10100003000000, 0x220004040],
    [], [], [], [0x30000024000000, 0x130001020], [], [0x400022000000, 0x330001010], [], [], [],
    [0x20100031000000, 0x420004000], [], [0x20200011000000, 0x440000030], [], [], [],
    [0x40200012000000, 0x300003010], [0x20200011000000, 0x40003030]]]

/-- The algebra $20_{83}$ is representable: the table is a local strategy, which gives a
representation on a countable set. -/
theorem representable_ra20 : Representable (ComplexAlgebra ra20) :=
  IntegralAtom.representable_of_fastStrategy [0, 2, 1, 4, 3]
    (FastRef.words [0xac9146cd05041041, 0x14c9950caa8641a8])
    ra20Strategy (by decide +kernel) (by decide +kernel) (FastRef.allParts (by decide +kernel))

end RACatalog.S0N2
