/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Catalog.Atoms4.S3N0.RA0056
public import Solution.Theory.Distinct
public import Solution.Theory.FastRefinement

/-!
# The integral relation algebra $56_{65}$ is representable
-/

@[expose] public section

namespace RACatalog.S3N0

open Cslib.RelationAlgebra IntegralAtom

/-- The mask of the cycles of `ra56`, which is the least labelling of its isomorphism
class. -/
theorem mask_ra56 :
    IsoClass.HasLeastMask (s := 3) (n := 0)
      [21, 42, 63, 26, 37, 31, 53, 47, 58, 27]
      ⟦⟨_, (inferInstance : LawfulAtomStructure ra56)⟩⟧ 0x7ae8a7e4eed28421 :=
  ⟨⟨_, _, rfl, by decide +kernel⟩, by decide +kernel⟩

/-- The cycles of a refinement of the atom structure of $56_{65}$, the atom structure of pairs of
distinct points of a dense subset of a circle of circumference 6 in which no distance is an integer,
where the atom of a pair records the integer part of the clockwise distance: the atom structure
`integral_cycles% (nsymm := [a, b, c]) (a, a, a) (a, a, b) (a, b, b) (a, b, c) (a, c, c) (a, c, c~)
(a, c~, c~) (a, c~, b~) (a, b~, b~) (b, b, c) (b, b, c~) (b, c, c~)`, with atoms coded as in
`IntegralAtom.code`. Bit `(a * 7 + b) * 7 + c` is set when `(a, b, c)` is a cycle. -/
noncomputable def ra56RefMask : ℕ :=
  FastRef.words
    [0x8a05010101010101, 0x5140e1286028a03, 0x9403e014a0460514, 0x40a05600f40a102,
     0xa60a100394154146, 0xa0ea0]

/-- The converses of the atoms of the refinement. -/
def ra56RefConv : List ℕ := [0, 2, 1, 4, 3, 6, 5]

/-- The local strategy of the refinement: entry `a * 7 + b` of list `c` is `[]` unless `(a, b)` is a
pair of diversity atoms whose product contains `c`, and is otherwise the number (`FastRef.words`)
whose base 16 digit `p * 7 + q` is the label of the edge from a new point witnessing `(a, b)` to a
point reached by `p` and left by `q`. -/
def ra56RefStrategy : List (List (List ℕ)) :=
  [[[], [], [], [], [], [], [], [], [], [0x2000000000000000, 0x4000003000000000,
    0x6000005000000000], [], [], [], [], [], [0x1000000000, 0x4000003000000000,
    0x6000005000000000], [], [], [], [], [], [], [], [], [], [0x4000002000000000,
    0x6000000000000000, 0x5000003000000000], [], [], [], [], [], [0x1000003000000000,
    0x5000000000, 0x4000006000000000], [], [], [], [], [], [], [], [], [], [0x6000004000000000,
    0x5000002000000000, 0x3000000000000000], [], [], [], [], [], [0x3000005000000000,
    0x1000006000000000, 0x4000000000], []],
   [[], [], [], [], [], [], [], [], [0x2000001000000000, 0x4000003030000020, 0x6000005050000040,
    0x6], [0x2000000200000000, 0x4000003010000040, 0x6000005030000060, 0x5], [], [], [], [], [],
    [0x1100000000, 0x4000003030000020, 0x6000005050000040, 0x6], [], [0x1000003100000000,
    0x2000005030000000, 0x4000006050000040, 0x6], [], [], [], [], [], [0x4000002200000000,
    0x6000001000000040, 0x5000003030000060, 0x5], [], [0x4000002400000000, 0x6000000020000060,
    0x5000003010000050, 0x3], [], [], [], [], [], [0x1000003300000000, 0x5050000010,
    0x4000006060000020, 0x4], [], [0x3000005300000000, 0x1000006050000010, 0x2000004060000000,
    0x4], [], [], [], [], [], [0x6000004400000000, 0x5000002020000060, 0x3000001000000050, 0x3],
    [], [0x6000004600000000, 0x5000002040000050, 0x3000000020000030, 0x1], [], [], [], [], [],
    [0x3000005500000000, 0x1000006060000030, 0x4040000010, 0x2], [0x5000006500000000,
    0x3000004060000030, 0x1000002040000010]],
   [[], [], [], [], [], [], [], [], [], [0x2000100000000000, 0x4040303000000002,
    0x6060005500000000], [], [0x4000002000000000, 0x6040301000000002, 0x5060003500000000], [],
    [], [], [0x301000000000, 0x4020503000000001, 0x6040005600000000], [0x2000101000000000,
    0x4040303000000000, 0x6060005500000000], [], [], [], [], [], [], [], [],
    [0x4000202000000000, 0x6060100000000004, 0x5050003300000000], [], [0x6000204000000000,
    0x5060002000000004, 0x3050001300000000], [], [0x1000303000000000, 0x2000505000000001,
    0x4040006600000000], [], [0x1000503000000000, 0x10605000000003, 0x4020006400000000], [], [],
    [], [], [], [], [], [], [0x5000406000000000, 0x3050204000000006, 0x1030002000000000],
    [0x6000404000000000, 0x5050202000000006, 0x3030000100000000], [], [], [],
    [0x3000505000000000, 0x1010606000000003, 0x2000004400000000], [], [0x3000605000000000,
    0x1030406000000005, 0x10004200000000], []],
   [[], [], [], [], [], [], [], [], [0x20000000000, 0x31004020, 0x500000050300640, 0x6], [],
    [0x100000000, 0x33002020, 0x600000050500440, 0x6], [], [], [], [], [], [], [0x10100000000,
    0x33002000, 0x600000050500440, 0x6], [], [0x10300000000, 0x53000010, 0x600000060500420,
    0x4], [], [], [0x20200000000, 0x10004040, 0x500000030300660, 0x5], [0x40200000000,
    0x2006040, 0x300000030100560, 0x5], [], [], [], [], [], [], [], [], [], [0x30300000000,
    0x55001010, 0x400000060600200, 0x4], [0x30500000000, 0x65001030, 0x400000040600010, 0x2],
    [], [], [0x40400000000, 0x22006060, 0x300000010000550, 0x3], [], [0x60400000000, 0x24005060,
    0x100000000200350, 0x3], [], [], [], [], [], [], [0x50600000000, 0x46003050, 0x20400130,
    0x1], [], [0x50500000000, 0x66003030, 0x200000040400110]],
   [[], [], [], [], [], [], [], [], [], [], [], [0x10000000000000, 0x440330000000202,
    0x60600505000000], [], [0x200000000000, 0x460130000000204, 0x50600305000000], [], [],
    [0x30100000000000, 0x240350000000100, 0x60400506000000], [], [0x10100000000000,
    0x440330000000002, 0x60600505000000], [], [], [], [], [], [], [], [0x20400000000000,
    0x650200000000406, 0x30500103000000], [0x20200000000000, 0x660010000000404,
    0x50500303000000], [], [0x50300000000000, 0x100560000000301, 0x40200604000000],
    [0x30300000000000, 0x20550000000101, 0x40400606000000], [], [], [], [], [], [], [],
    [0x40600000000000, 0x530420000000605, 0x10300200000000], [], [0x40400000000000,
    0x550220000000606, 0x30300001000000], [], [], [0x50500000000000, 0x110660000000303,
    0x20000404000000], [], [0x60500000000000, 0x310640000000503, 0x100402000000], [], [], []],
   [[], [], [], [], [], [], [], [], [], [], [0x2000000000000, 0x103042000, 0x605000000530406],
    [], [0x10000000000, 0x303022000, 0x606000000550404], [], [], [], [], [], [],
    [0x1010000000000, 0x303020000, 0x606000000550404], [0x1030000000000, 0x305001000,
    0x406000000650204], [], [0x4020000000000, 0x200064000, 0x503000000310605], [],
    [0x2020000000000, 0x1044000, 0x505000000330606], [], [], [], [], [], [], [],
    [0x3050000000000, 0x506013000, 0x204000000460100], [], [0x3030000000000, 0x505011000,
    0x404000000660002], [], [0x4040000000000, 0x202066000, 0x303000000100505], [0x6040000000000,
    0x402056000, 0x301000000020503], [], [], [], [], [], [], [0x5060000000000, 0x604035000,
    0x100000000240301], [], [0x5050000000000, 0x606033000, 0x2000000440101], [], []],
   [[], [], [], [], [], [], [], [], [], [], [], [], [0x20000000000000, 0x600010300020400,
    0x6500003050004], [0x1000000000000, 0x400030300020200, 0x6600005050004], [], [], [], [],
    [0x13000000000000, 0x400030500010000, 0x4600005060002], [], [0x11000000000000,
    0x400030300000200, 0x6600005050004], [], [], [], [0x42000000000000, 0x500020000040600,
    0x5300001030006], [], [0x22000000000000, 0x600000100040400, 0x5500003030006], [], [], [],
    [0x35000000000000, 0x50600030100, 0x2400006040001], [], [0x33000000000000,
    0x200050500010100, 0x4400006060000], [], [], [], [0x64000000000000, 0x300040200060500,
    0x3100002000005], [], [0x44000000000000, 0x500020200060600, 0x3300000010005], [], [], [],
    [], [0x56000000000000, 0x100060400050300, 0x1000004020003], [0x55000000000000,
    0x100060600030300, 0x200004040001], [], [], [], []]]

/-- Part 0 of the check of the strategy of the refinement: the edges labelled 0. -/
theorem ra56_part0 :
    FastRef.checkPart 7 ra56RefConv ra56RefMask
      (RACert.nth [] ra56RefStrategy 0) 0 = true := by
  decide +kernel

/-- Part 1 of the check of the strategy of the refinement: the edges labelled 1. -/
theorem ra56_part1 :
    FastRef.checkPart 7 ra56RefConv ra56RefMask
      (RACert.nth [] ra56RefStrategy 1) 1 = true := by
  decide +kernel

/-- Part 2 of the check of the strategy of the refinement: the edges labelled 2. -/
theorem ra56_part2 :
    FastRef.checkPart 7 ra56RefConv ra56RefMask
      (RACert.nth [] ra56RefStrategy 2) 2 = true := by
  decide +kernel

/-- Part 3 of the check of the strategy of the refinement: the edges labelled 3. -/
theorem ra56_part3 :
    FastRef.checkPart 7 ra56RefConv ra56RefMask
      (RACert.nth [] ra56RefStrategy 3) 3 = true := by
  decide +kernel

/-- Part 4 of the check of the strategy of the refinement: the edges labelled 4. -/
theorem ra56_part4 :
    FastRef.checkPart 7 ra56RefConv ra56RefMask
      (RACert.nth [] ra56RefStrategy 4) 4 = true := by
  decide +kernel

/-- Part 5 of the check of the strategy of the refinement: the edges labelled 5. -/
theorem ra56_part5 :
    FastRef.checkPart 7 ra56RefConv ra56RefMask
      (RACert.nth [] ra56RefStrategy 5) 5 = true := by
  decide +kernel

/-- Part 6 of the check of the strategy of the refinement: the edges labelled 6. -/
theorem ra56_part6 :
    FastRef.checkPart 7 ra56RefConv ra56RefMask
      (RACert.nth [] ra56RefStrategy 6) 6 = true := by
  decide +kernel

/-- The algebra $56_{65}$ is representable: the list maps the atoms of the refinement onto its
atoms, and the table is a local strategy for the refinement, which gives a representation on a
countable set. -/
theorem representable_ra56 : Representable (ComplexAlgebra ra56) :=
  IntegralAtom.representable_of_fastRefinement 7 ra56RefConv ra56RefMask
    [0, 2, 2, 1, 1, 3, 3]
    ra56RefStrategy (by decide +kernel) (by decide +kernel)
    (FastRef.allLt_succ ra56_part6 <|
      FastRef.allLt_succ ra56_part5 <|
      FastRef.allLt_succ ra56_part4 <|
      FastRef.allLt_succ ra56_part3 <|
      FastRef.allLt_succ ra56_part2 <|
      FastRef.allLt_succ ra56_part1 <|
      FastRef.allLt_succ ra56_part0 <|
      FastRef.allLt_zero)

end RACatalog.S3N0
