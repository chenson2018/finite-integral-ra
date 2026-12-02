/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Catalog.Atoms4.S3N0.RA0051
public import Solution.Theory.Distinct
public import Solution.Theory.FastRefinement

/-!
# The integral relation algebra $51_{65}$ is representable
-/

@[expose] public section

namespace RACatalog.S3N0

open Cslib.RelationAlgebra IntegralAtom

/-- The mask of the cycles of `ra51`, which is the least labelling of its isomorphism
class. -/
theorem mask_ra51 :
    IsoClass.HasLeastMask (s := 3) (n := 0)
      [21, 42, 63, 26, 37, 31, 53, 47, 58, 27]
      ⟦⟨_, (inferInstance : LawfulAtomStructure ra51)⟩⟧ 0x7ae8a5a4ead28421 :=
  ⟨⟨_, _, rfl, by decide +kernel⟩, by decide +kernel⟩

/-- The cycles of a refinement of the atom structure of $51_{65}$, the atom structure of pairs of
distinct points of a dense linear order whose points are divided into 3 dense classes, numbered
modulo 3, where the atom of a pair records the difference of the two classes and the order of the
two points: the atom structure `integral_cycles% (nsymm := [a, b, c]) (a, a, a) (a, b, b) (a, c, b)
(a, c, c) (a, c~, c~) (a, b~, c~) (a, b~, b~) (b, b, c~) (b, c, c~)`, with atoms coded as in
`IntegralAtom.code`. Bit `(a * 7 + b) * 7 + c` is set when `(a, b, c)` is a cycle. -/
noncomputable def ra51RefMask : ℕ :=
  FastRef.words
    [0x8205010101010101, 0x14040e12028a0203, 0x5403c05020450404, 0x840a02200e428100,
     0x1508100390094102, 0x80ea0]

/-- The converses of the atoms of the refinement. -/
def ra51RefConv : List ℕ := [0, 2, 1, 4, 3, 6, 5]

/-- The local strategy of the refinement: entry `a * 7 + b` of list `c` is `[]` unless `(a, b)` is a
pair of diversity atoms whose product contains `c`, and is otherwise the number (`FastRef.words`)
whose base 16 digit `p * 7 + q` is the label of the edge from a new point witnessing `(a, b)` to a
point reached by `p` and left by `q`. -/
def ra51RefStrategy : List (List (List ℕ)) :=
  [[[], [], [], [], [], [], [], [], [], [0x2000000000000000, 0x4000003000000000,
    0x6000005000000000], [], [], [], [], [], [0x1000000000, 0x4000003000000000,
    0x6000005000000000], [], [], [], [], [], [], [], [], [], [0x4000004000000000,
    0x5000000000000000, 0x5000002000000000], [], [], [], [], [], [0x3000003000000000,
    0x6000000000, 0x1000006000000000], [], [], [], [], [], [], [], [], [], [0x4000006000000000,
    0x5000001000000000, 0x3000000000000000], [], [], [], [], [], [0x5000003000000000,
    0x2000006000000000, 0x4000000000], []],
   [[], [], [], [], [], [], [], [], [0x2000001000000000, 0x4000303000000000,
    0x6060005000000000], [0x2000000200000000, 0x4000503000000000, 0x6040005000000000], [], [],
    [], [], [], [0x1100000000, 0x4000303000000000, 0x6060005000000000], [], [], [], [], [], [],
    [], [], [], [0x4000004400000000, 0x5000200000000000, 0x5050002000000000], [],
    [0x4000006400000000, 0x5000001000000000, 0x3050002000000000], [], [], [],
    [0x3000003300000000, 0x606000000000, 0x1010006000000000], [], [], [], [], [], [], [], [],
    [], [0x4000006600000000, 0x5000101000000000, 0x3030000000000000], [], [], [],
    [0x5000003300000000, 0x2000606000000000, 0x1000004000000000], [], [0x5000003500000000,
    0x2000406000000000, 0x20004000000000], []],
   [[], [], [], [], [], [], [], [], [], [0x2000000000000000, 0x4000003000000002,
    0x6000005050000040], [], [], [], [], [], [0x1000000000, 0x4000003000000001,
    0x6000005030000060], [0x2000001000000000, 0x4000003000000000, 0x6000005050000040], [], [],
    [], [], [], [], [], [], [0x4000004000000000, 0x5000000000000004, 0x5000002020000050], [],
    [], [], [], [], [0x3000003000000000, 0x6000000003, 0x1000006060000010], [],
    [0x5000003000000000, 0x2000006000000003, 0x1000004060000000], [], [], [], [], [],
    [0x4000006000000000, 0x5000001000000004, 0x3000002000000050], [], [0x4000006000000000,
    0x5000001000000006, 0x3000000010000030], [], [], [], [], [], [0x5000003000000000,
    0x2000006000000005, 0x4040000020], []],
   [[], [], [], [], [], [], [], [], [], [], [0x1000000000000, 0x33000020, 0x600000000050400,
    0x6], [], [0x20000000000, 0x35000020, 0x600000000050400, 0x4], [], [], [], [],
    [0x1010000000000, 0x33000000, 0x600000000050400, 0x6], [], [], [], [], [0x6040000000000,
    0x10000040, 0x300000000020500, 0x5], [0x4040000000000, 0x2000040, 0x500000000020500, 0x5],
    [], [], [], [], [], [], [], [], [], [], [0x3030000000000, 0x66000030, 0x100000000060000,
    0x1], [], [0x6060000000000, 0x11000040, 0x300000000000500, 0x3], [], [], [], [], [], [], [],
    [], [], [0x3050000000000, 0x64000050, 0x40200, 0x2], [], [0x3030000000000, 0x66000050,
    0x100000000040200]],
   [[], [], [], [], [], [], [], [], [], [], [], [0x0, 0x440030000020200, 0x6000505000000], [],
    [], [], [], [], [], [0x100000000000, 0x440030000020000, 0x6000505000000], [],
    [0x100000000000, 0x640030000000100, 0x6000305000000], [], [], [], [], [], [0x400000000000,
    0x550000000040400, 0x5000202000000], [], [], [0x300000000000, 0x100060000030300,
    0x1000606000000], [0x300000000000, 0x20060000050300, 0x1000604000000], [], [], [], [], [],
    [], [], [0x600000000000, 0x350010000040600, 0x3000100000000], [], [0x600000000000,
    0x550010000040400, 0x3000002000000], [], [], [], [0x300000000000, 0x220060000050500,
    0x404000000], [], [], [], []],
   [[], [], [], [], [], [], [], [], [], [], [], [], [0x0, 0x30002020, 0x600000000550404], [],
    [], [], [], [0x1000000000000, 0x30001000, 0x600000000350406], [], [0x1000000000000,
    0x30000020, 0x600000000550404], [], [], [], [0x4000000000000, 0x4040, 0x500000000220505],
    [], [], [], [], [], [], [], [], [0x3000000000000, 0x60003050, 0x100000000640200], [],
    [0x3000000000000, 0x60003030, 0x100000000660001], [], [0x6000000000000, 0x10006040,
    0x300000000100503], [0x6000000000000, 0x10004040, 0x300000000020505], [], [], [], [], [],
    [], [], [], [0x3000000000000, 0x60005050, 0x440202], [], []],
   [[], [], [], [], [], [], [], [], [], [], [], [0x20000000000000, 0x40030500020000,
    0x6400005000000], [], [0x100000000000, 0x40030300020000, 0x6600005000000], [], [], [], [],
    [], [], [0x10100000000000, 0x40030300000000, 0x6600005000000], [], [], [],
    [0x40600000000000, 0x50010000040000, 0x3500002000000], [], [0x40400000000000,
    0x50000200040000, 0x5500002000000], [], [], [0x30300000000000, 0x60600030000,
    0x1100006000000], [], [], [], [], [], [], [], [], [0x60600000000000, 0x50010100040000,
    0x3300000000000], [], [], [], [], [0x30300000000000, 0x20060600050000, 0x1000004000000],
    [0x50300000000000, 0x20060400050000, 0x200004000000], [], [], [], []]]

/-- Part 0 of the check of the strategy of the refinement: the edges labelled 0. -/
theorem ra51_part0 :
    FastRef.checkPart 7 ra51RefConv ra51RefMask
      (RACert.nth [] ra51RefStrategy 0) 0 = true := by
  decide +kernel

/-- Part 1 of the check of the strategy of the refinement: the edges labelled 1. -/
theorem ra51_part1 :
    FastRef.checkPart 7 ra51RefConv ra51RefMask
      (RACert.nth [] ra51RefStrategy 1) 1 = true := by
  decide +kernel

/-- Part 2 of the check of the strategy of the refinement: the edges labelled 2. -/
theorem ra51_part2 :
    FastRef.checkPart 7 ra51RefConv ra51RefMask
      (RACert.nth [] ra51RefStrategy 2) 2 = true := by
  decide +kernel

/-- Part 3 of the check of the strategy of the refinement: the edges labelled 3. -/
theorem ra51_part3 :
    FastRef.checkPart 7 ra51RefConv ra51RefMask
      (RACert.nth [] ra51RefStrategy 3) 3 = true := by
  decide +kernel

/-- Part 4 of the check of the strategy of the refinement: the edges labelled 4. -/
theorem ra51_part4 :
    FastRef.checkPart 7 ra51RefConv ra51RefMask
      (RACert.nth [] ra51RefStrategy 4) 4 = true := by
  decide +kernel

/-- Part 5 of the check of the strategy of the refinement: the edges labelled 5. -/
theorem ra51_part5 :
    FastRef.checkPart 7 ra51RefConv ra51RefMask
      (RACert.nth [] ra51RefStrategy 5) 5 = true := by
  decide +kernel

/-- Part 6 of the check of the strategy of the refinement: the edges labelled 6. -/
theorem ra51_part6 :
    FastRef.checkPart 7 ra51RefConv ra51RefMask
      (RACert.nth [] ra51RefStrategy 6) 6 = true := by
  decide +kernel

/-- The algebra $51_{65}$ is representable: the list maps the atoms of the refinement onto its
atoms, and the table is a local strategy for the refinement, which gives a representation on a
countable set. -/
theorem representable_ra51 : Representable (ComplexAlgebra ra51) :=
  IntegralAtom.representable_of_fastRefinement 7 ra51RefConv ra51RefMask
    [0, 2, 2, 1, 1, 3, 3]
    ra51RefStrategy (by decide +kernel) (by decide +kernel)
    (FastRef.allLt_succ ra51_part6 <|
      FastRef.allLt_succ ra51_part5 <|
      FastRef.allLt_succ ra51_part4 <|
      FastRef.allLt_succ ra51_part3 <|
      FastRef.allLt_succ ra51_part2 <|
      FastRef.allLt_succ ra51_part1 <|
      FastRef.allLt_succ ra51_part0 <|
      FastRef.allLt_zero)

end RACatalog.S3N0
