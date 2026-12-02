/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Catalog.Atoms5.S4N0.RA0299
public import Solution.Theory.Distinct
public import Solution.Theory.FastRefinement

/-!
# The integral relation algebra $299_{3013}$ is representable
-/

@[expose] public section

namespace RACatalog.S4N0

open Cslib.RelationAlgebra IntegralAtom

/-- The mask of the cycles of `ra299`, which is the least labelling of its isomorphism
class. -/
theorem mask_ra299 :
    IsoClass.HasLeastMask (s := 4) (n := 0)
      [31, 62, 93, 124, 37, 56, 43, 81, 49, 106, 68, 87, 74, 112, 99, 118, 38, 39, 44, 69]
      ⟦⟨_, (inferInstance : LawfulAtomStructure ra299)⟩⟧ 0x1f85ad0824c6458dbe12c6e6c5041041 :=
  ⟨⟨_, _, rfl, by decide +kernel⟩, by decide +kernel⟩

/-- The cycles of a refinement of the atom structure of $299_{3013}$, the atom structure of an
integral atom structure with 6 diversity atoms whose cycles were found by a SAT search (`certgen
refine`, split 2.0,0.1,1.0,1.0), which replaces a by a, b; b by e and e~: the atom structure
`integral_cycles% (symm := [a, b, c, d]) (nsymm := e) (a, a, a) (a, a, c) (a, a, d) (a, b, d) (a, c,
e~) (a, d, d) (a, d, e) (a, d, e~) (a, e~, e~) (b, b, b) (b, b, c) (b, b, d) (b, c, e) (b, d, d) (b,
d, e) (b, d, e~) (b, e, e) (c, c, c) (c, d, d) (c, e, e) (c, e~, e~) (d, d, d) (d, d, e) (d, e, e)
(d, e, e~) (d, e~, e~)`, with atoms coded as in `IntegralAtom.code`. Bit `(a * 7 + b) * 7 + c` is
set when `(a, b, c)` is a cycle. -/
noncomputable def ra299RefMask : ℕ :=
  FastRef.words
    [0x1b05010101010101, 0x921d2012c10ed088, 0x888809888841071d, 0x841dbb7f21dbb108,
     0x1582100e90ec9083, 0x1037da]

/-- The converses of the atoms of the refinement. -/
def ra299RefConv : List ℕ := [0, 1, 2, 3, 4, 6, 5]

/-- The local strategy of the refinement: entry `a * 7 + b` of list `c` is `[]` unless `(a, b)` is a
pair of diversity atoms whose product contains `c`, and is otherwise the number (`FastRef.words`)
whose base 16 digit `p * 7 + q` is the label of the edge from a new point witnessing `(a, b)` to a
point reached by `p` and left by `q`. -/
def ra299RefStrategy : List (List (List ℕ)) :=
  [[[], [], [], [], [], [], [], [], [0x0, 0x100000004, 0x4000004000000004], [], [], [], [], [],
    [], [], [0x400000000, 0x200000000, 0x4000004000000004], [], [], [], [], [], [], [],
    [0x500000000, 0x6, 0x2000001000000004], [], [], [], [], [], [], [], [0x400000000,
    0x400000006, 0x4000001000000000], [], [], [], [], [], [], [], [], [0x400000000, 0x100000004,
    0x4000000000000004], [], [], [], [], [], [0x400000000, 0x200000004, 0x4000000004], []],
   [[], [], [], [], [], [], [], [], [0x410000000000, 0x440060001000400, 0x6460000040000444], [],
    [0x400100000000, 0x610060001000400, 0x6430000040000164], [0x40400000000, 0x650010001000400,
    0x4440000040000124], [], [], [], [], [], [], [0x440400000000, 0x250020002000000,
    0x4440000040000524], [], [], [], [0x110100000000, 0x440030000000600, 0x6660000010000444],
    [], [], [], [0x550500000000, 0x440000003000600, 0x2220000010000444], [], [],
    [0x110400000000, 0x400040004000600, 0x4610000010000444], [0x120400000000, 0x40040004000600,
    0x4620000010000444], [], [0x440400000000, 0x650040004000400, 0x4440000040000120],
    [0x450500000000, 0x440040004000600, 0x2420000010000404], [0x110400000000, 0x440040004000600,
    0x4610000010000044], [], [], [], [], [0x440400000000, 0x250010001000400,
    0x4440000000000524], [], [], [], [], [], [0x430500000000, 0x650020005000400,
    0x2400000040000124], [0x440500000000, 0x650020005000400, 0x2040000040000124],
    [0x450400000000, 0x440020005000400, 0x420000040000444], []],
   [[], [], [], [], [], [], [], [], [], [], [], [0x0, 0x250100010000444, 0x400004044000524], [],
    [], [], [], [0x400000000000, 0x440500020000420, 0x400005045000444], [0x400000000000,
    0x250500020000402, 0x400005043000524], [0x400000000000, 0x650200020000044,
    0x400004044000124], [], [], [], [], [0x500000000000, 0x440300000000222, 0x200005055000444],
    [], [], [], [0x500000000000, 0x440000030000666, 0x200001011000444], [], [0x400000000000,
    0x400400040000214, 0x400004051000444], [0x400000000000, 0x40400040000424,
    0x400004042000444], [], [0x400000000000, 0x440400040000242, 0x400005054000440],
    [0x400000000000, 0x440400040000224, 0x400004052000404], [0x400000000000, 0x440400040000414,
    0x400004041000044], [], [], [], [0x400000000000, 0x650100060000436, 0x400001040000124],
    [0x400000000000, 0x650100010000444, 0x400004004000124], [], [0x400000000000,
    0x440100060000464, 0x400000041000444], [], [], [], [], [0x400000000000, 0x250200020000444,
    0x4044000524], [], []],
   [[], [], [], [], [], [], [], [], [0x40000000000000, 0x100004004, 0x4004004000040004], [], [],
    [], [], [0x400000000, 0x100004004, 0x4004004000040004], [], [], [0x40000400000000,
    0x200004000, 0x4004004000040004], [], [], [0x40000400000000, 0x200000004,
    0x4004004000040004], [], [], [], [], [0x50000500000000, 0x6006, 0x2002001000010004], [], [],
    [], [], [], [], [], [0x10000400000000, 0x400006004, 0x4006004000010000], [], [], [],
    [0x40000400000000, 0x100004004, 0x4004004000000004], [], [], [], [], [0x40000400000000,
    0x100004004, 0x4004000000040004], [], [], [0x40000400000000, 0x200004004,
    0x4000004000040004], [], [], [0x40000400000000, 0x200004004, 0x4004000040004], []],
   [[], [], [], [], [], [], [], [], [0x4044404000000000, 0x1440001000044404, 0x4404404440440444,
    0x4], [0x4044400400000000, 0x2440001000044404, 0x4404404440440444, 0x4], [],
    [0x4044004400000000, 0x4650001000044404, 0x4404404440440124, 0x4], [0x4040404400000000,
    0x5440001000044404, 0x4404404440440444, 0x4], [0x4004404400000000, 0x6440001000044404,
    0x4404404440440444, 0x4], [], [0x44404400000000, 0x1440002000044404, 0x4404404440440444,
    0x4], [0x4044404400000000, 0x2440002000044400, 0x4404404440440444, 0x4], [],
    [0x4044404400000000, 0x4650002000044004, 0x4404404440440124, 0x4], [0x4044404400000000,
    0x5440002000040404, 0x4404404440440444, 0x4], [0x4044404400000000, 0x6440002000004404,
    0x4404404440440444, 0x4], [], [], [], [], [0x6055505500000000, 0x4440000000066606,
    0x2202201110110444, 0x2], [], [], [], [0x4044104400000000, 0x1400004000044604,
    0x4604404410440444, 0x4], [0x4044104400000000, 0x2040004000044604, 0x4604404410440444, 0x4],
    [0x5012406500000000, 0x650004000012406, 0x2406501240650124, 0x1], [0x6014401400000000,
    0x4440004000066606, 0x4406401110110440, 0x6], [0x4044104400000000, 0x2440004000044604,
    0x4604404410440404, 0x4], [0x4044104400000000, 0x1440004000044604, 0x4604404410440044, 0x4],
    [], [0x4044404400000000, 0x1440006000044404, 0x4404404440400444, 0x4], [0x4044404400000000,
    0x2440006000044404, 0x4404404440040444, 0x4], [], [0x4044404400000000, 0x4650006000044404,
    0x4404404400440124, 0x4], [0x4044404400000000, 0x5440006000044404, 0x4404404040440444, 0x4],
    [0x4044404400000000, 0x6440006000044404, 0x4404400440440444, 0x4], [], [0x4044404400000000,
    0x1440002000044404, 0x4404004440440444, 0x4], [0x4044404400000000, 0x2440002000044404,
    0x4400404440440444, 0x4], [], [0x4044404400000000, 0x4650002000044404, 0x4004404440440124,
    0x4], [0x4044404400000000, 0x5440002000044404, 0x404404440440444, 0x4], [0x4044404400000000,
    0x6440002000044404, 0x4404404440440444]],
   [[], [], [], [], [], [], [], [], [], [], [], [0x0, 0x250010001004440, 0x400000044040524], [],
    [], [], [], [], [0x400000000000, 0x650020005002400, 0x400000043050124], [0x400000000000,
    0x650020005002040, 0x400000044050124], [0x400000000000, 0x440020005000420,
    0x400000045040444], [], [], [0x500000000000, 0x440030000006660, 0x200000011010444], [], [],
    [], [0x500000000000, 0x440000003002220, 0x200000055050444], [], [], [0x400000000000,
    0x400040004006660, 0x400000011010444], [0x400000000000, 0x40040004004620,
    0x400000012040444], [], [0x400000000000, 0x650040004004440, 0x400000044040120],
    [0x400000000000, 0x440040004004620, 0x400000012040404], [0x400000000000, 0x440040004004610,
    0x400000011040044], [], [0x400000000000, 0x440060001004460, 0x400000041000444], [],
    [0x400000000000, 0x610060001006430, 0x400000040010164], [0x400000000000, 0x650010001004440,
    0x400000004040124], [], [], [], [], [], [], [0x400000000000, 0x250020002004440, 0x44040524],
    [], []],
   [[], [], [], [], [], [], [], [], [], [], [0x10400000000000, 0x650100060000400,
    0x436000040000124], [0x10040000000000, 0x650100060000400, 0x446000040000124], [],
    [0x410000000000, 0x440100060000400, 0x464000040000444], [], [], [], [], [0x40440000000000,
    0x250200020000000, 0x444000040000524], [], [], [], [], [0x50550000000000, 0x440300000000600,
    0x222000010000444], [], [], [], [0x10110000000000, 0x440000030000600, 0x666000010000444],
    [], [0x40160000000000, 0x400400040000600, 0x664000010000444], [0x50450000000000,
    0x40400040000600, 0x422000010000444], [], [0x10440000000000, 0x650400040000400,
    0x446000040000120], [0x40150000000000, 0x440400040000600, 0x654000010000404],
    [0x40160000000000, 0x440400040000600, 0x664000010000044], [], [], [], [], [0x40440000000000,
    0x250100010000400, 0x444000000000524], [], [], [], [], [0x40450000000000, 0x440500020000400,
    0x420000040000444], [0x50430000000000, 0x250500020000400, 0x402000040000524],
    [0x40440000000000, 0x650200020000400, 0x44000040000124], [], []]]

/-- Part 0 of the check of the strategy of the refinement: the edges labelled 0. -/
theorem ra299_part0 :
    FastRef.checkPart 7 ra299RefConv ra299RefMask
      (RACert.nth [] ra299RefStrategy 0) 0 = true := by
  decide +kernel

/-- Part 1 of the check of the strategy of the refinement: the edges labelled 1. -/
theorem ra299_part1 :
    FastRef.checkPart 7 ra299RefConv ra299RefMask
      (RACert.nth [] ra299RefStrategy 1) 1 = true := by
  decide +kernel

/-- Part 2 of the check of the strategy of the refinement: the edges labelled 2. -/
theorem ra299_part2 :
    FastRef.checkPart 7 ra299RefConv ra299RefMask
      (RACert.nth [] ra299RefStrategy 2) 2 = true := by
  decide +kernel

/-- Part 3 of the check of the strategy of the refinement: the edges labelled 3. -/
theorem ra299_part3 :
    FastRef.checkPart 7 ra299RefConv ra299RefMask
      (RACert.nth [] ra299RefStrategy 3) 3 = true := by
  decide +kernel

/-- Part 4 of the check of the strategy of the refinement: the edges labelled 4. -/
theorem ra299_part4 :
    FastRef.checkPart 7 ra299RefConv ra299RefMask
      (RACert.nth [] ra299RefStrategy 4) 4 = true := by
  decide +kernel

/-- Part 5 of the check of the strategy of the refinement: the edges labelled 5. -/
theorem ra299_part5 :
    FastRef.checkPart 7 ra299RefConv ra299RefMask
      (RACert.nth [] ra299RefStrategy 5) 5 = true := by
  decide +kernel

/-- Part 6 of the check of the strategy of the refinement: the edges labelled 6. -/
theorem ra299_part6 :
    FastRef.checkPart 7 ra299RefConv ra299RefMask
      (RACert.nth [] ra299RefStrategy 6) 6 = true := by
  decide +kernel

/-- The algebra $299_{3013}$ is representable: the list maps the atoms of the refinement onto its
atoms, and the table is a local strategy for the refinement, which gives a representation on a
countable set. -/
theorem representable_ra299 : Representable (ComplexAlgebra ra299) :=
  IntegralAtom.representable_of_fastRefinement 7 ra299RefConv ra299RefMask
    [0, 1, 1, 3, 4, 2, 2]
    ra299RefStrategy (by decide +kernel) (by decide +kernel)
    (FastRef.allLt_succ ra299_part6 <|
      FastRef.allLt_succ ra299_part5 <|
      FastRef.allLt_succ ra299_part4 <|
      FastRef.allLt_succ ra299_part3 <|
      FastRef.allLt_succ ra299_part2 <|
      FastRef.allLt_succ ra299_part1 <|
      FastRef.allLt_succ ra299_part0 <|
      FastRef.allLt_zero)

end RACatalog.S4N0
