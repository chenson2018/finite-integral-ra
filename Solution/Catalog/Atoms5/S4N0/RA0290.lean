/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Catalog.Atoms5.S4N0.RA0290
public import Solution.Theory.Distinct
public import Solution.Theory.FastRefinement

/-!
# The integral relation algebra $290_{3013}$ is representable
-/

@[expose] public section

namespace RACatalog.S4N0

open Cslib.RelationAlgebra IntegralAtom

/-- The mask of the cycles of `ra290`, which is the least labelling of its isomorphism
class. -/
theorem mask_ra290 :
    IsoClass.HasLeastMask (s := 4) (n := 0)
      [31, 62, 93, 124, 37, 56, 43, 81, 49, 106, 68, 87, 74, 112, 99, 118, 38, 39, 44, 69]
      ⟦⟨_, (inferInstance : LawfulAtomStructure ra290)⟩⟧ 0x1f85ad08244645855d12c6d7c5041041 :=
  ⟨⟨_, _, rfl, by decide +kernel⟩, by decide +kernel⟩

/-- The cycles of a refinement of the atom structure of $290_{3013}$, the atom structure of an
integral atom structure with 6 diversity atoms whose cycles were found by a SAT search (`certgen
refine`, split 0.1,1.0,0.1,1.0), which replaces a by c and c~; c by d and d~: the atom structure
`integral_cycles% (symm := [a, b]) (nsymm := [c, d]) (a, a, a) (a, a, b) (a, b, b) (a, b, c) (a, b,
c~) (a, c, c) (a, c, d~) (a, c~, c~) (a, c~, d) (b, b, b) (b, b, c) (b, b, d) (b, c, c) (b, c, c~)
(b, c~, c~) (c, c, c~) (c, c, d) (d, d, d~)`, with atoms coded as in `IntegralAtom.code`. Bit `(a *
7 + b) * 7 + c` is set when `(a, b, c)` is a cycle. -/
noncomputable def ra290RefMask : ℕ :=
  FastRef.words
    [0x705010101010101, 0x8f7f3c104106930f, 0x83b43d30404087, 0x400844c0e79a102, 0x80411000c0100821,
     0x200208]

/-- The converses of the atoms of the refinement. -/
def ra290RefConv : List ℕ := [0, 1, 2, 4, 3, 6, 5]

/-- The local strategy of the refinement: entry `a * 7 + b` of list `c` is `[]` unless `(a, b)` is a
pair of diversity atoms whose product contains `c`, and is otherwise the number (`FastRef.words`)
whose base 16 digit `p * 7 + q` is the label of the edge from a new point witnessing `(a, b)` to a
point reached by `p` and left by `q`. -/
def ra290RefStrategy : List (List (List ℕ)) :=
  [[[], [], [], [], [], [], [], [], [0x0, 0x2000002000000002, 0x3000004000000000], [], [], [],
    [], [], [], [], [0x300000000, 0x1000004000000000, 0x2000002000000000], [], [], [], [], [],
    [], [], [], [0x400000000, 0x3000000000000002, 0x1000003000000000], [], [], [], [], [],
    [0x300000000, 0x4000000002, 0x4000001000000000], [], [], [], [], [], [], [], [], [],
    [0x300000000, 0x1000004000000002, 0x5000000000000000], [], [], [], [], [], [0x400000000,
    0x3000001000000002, 0x6000000000], []],
   [[], [], [], [], [], [], [], [], [0x2000002000000000, 0x2200032020000222, 0x300000004000400],
    [0x4000000200000000, 0x2200022020000132, 0x300000004000200], [], [], [], [], [],
    [0x3200000000, 0x2100032040000222, 0x200000002000400], [0x2000003300000000,
    0x1100024040000220, 0x200000002000200], [0x2000003300000000, 0x1100044040000202,
    0x200000002000100], [0x2000002400000000, 0x3200011020000022, 0x200000002000300], [], [], [],
    [], [0x4000002400000000, 0x3200021000000132, 0x100000003000200], [], [0x4000002400000000,
    0x3200010020000132, 0x100000003000300], [0x4000002400000000, 0x3200001020000132,
    0x100000003000600], [], [], [], [0x2000002300000000, 0x1000024020000222, 0x400000001000200],
    [0x2000003300000000, 0x100044040000222, 0x400000001000100], [], [], [0x3000002300000000,
    0x1200054020000412, 0x400000001000000], [], [], [], [0x2000003300000000, 0x1100044040000222,
    0x500000000000100], [], [], [], [], [], [], [], [0x2000004400000000, 0x3300011010000222,
    0x6000300], [], []],
   [[], [], [], [], [], [], [], [], [0x2000222000000000, 0x2220002222043222, 0x3000000400002],
    [0x4000220200000000, 0x2220002222022132, 0x3000000400002], [0x2000202200000000,
    0x2220002222014222, 0x3000000400002], [0x4000022200000000, 0x2220002222031132,
    0x3000000400002], [], [], [], [0x323200000000, 0x2110002442043222, 0x2000000200002],
    [0x2000333300000000, 0x1110004444022220, 0x2000000200001], [0x2000223300000000,
    0x1120004242014202, 0x2000000200002], [0x2000232400000000, 0x3220001224031022,
    0x2000000200001], [0x4000132400000000, 0x3240001324060132, 0x2000000200001],
    [0x3000412300000000, 0x1230004123005412, 0x2000000200004], [], [0x2000222200000000,
    0x2220002220043222, 0x1000000300002], [0x4000222400000000, 0x3220001202022132,
    0x1000000300002], [0x2000222200000000, 0x2220002022014222, 0x1000000300002],
    [0x4000222400000000, 0x3220000222031132, 0x1000000300002], [], [], [], [0x2000223200000000,
    0x2100002242043222, 0x4000000100002], [0x2000332300000000, 0x1010004424022222,
    0x4000000100001], [0x2000223300000000, 0x120004242014222, 0x4000000100002],
    [0x2000223200000000, 0x2120002242031222, 0x4000000100000], [], [], [], [],
    [0x2000333300000000, 0x1110004444022222, 0x5000000000001], [], [], [], [], [], [],
    [0x2000444400000000, 0x3330001111022222, 0x600003], [], [], [], []],
   [[], [], [], [], [], [], [], [], [], [0x4020020000000000, 0x200000022000132, 0x300040000022],
    [0x2010002000000000, 0x200000022000222, 0x300040000042], [], [], [0x3000012000000000,
    0x200000023000412, 0x300040000054], [], [0x40023000000000, 0x100000042000222,
    0x200020000032], [0x2020033000000000, 0x100000044000220, 0x200020000021],
    [0x2010023000000000, 0x100000042000202, 0x200020000042], [0x2030033000000000,
    0x100000044000022, 0x200020000011], [], [], [], [0x2040024000000000, 0x300000010000222,
    0x100030000032], [0x2020024000000000, 0x300000002000222, 0x100030000022], [], [], [], [],
    [], [], [0x2020033000000000, 0x44000222, 0x400010000021], [], [0x2030023000000000,
    0x100000042000222, 0x400010000010], [0x4060032000000000, 0x200000024000132, 0x400010000001],
    [], [], [], [], [], [0x2030033000000000, 0x100000044000222, 0x500000000011], [], [], [],
    [0x2040044000000000, 0x300000011000222, 0x60000033], [], [], [], [], []],
   [[], [], [], [], [], [], [], [], [], [0x4002200000000000, 0x220200220000132,
    0x30000000040000], [], [0x4001002000000000, 0x220300220000132, 0x30000000040000],
    [0x4000102000000000, 0x240600320000132, 0x30000000040000], [], [], [0x3303000000000,
    0x110400440000222, 0x20000000020000], [0x2002303000000000, 0x110200440000220,
    0x20000000020000], [0x2004203000000000, 0x120100240000202, 0x20000000020000],
    [0x2001203000000000, 0x120300240000022, 0x20000000020000], [], [], [], [],
    [0x2002204000000000, 0x320200200000222, 0x10000000030000], [0x2004204000000000,
    0x320100010000222, 0x10000000030000], [], [], [0x3005402000000000, 0x230000120000412,
    0x10000000030000], [], [0x2003203000000000, 0x100400240000222, 0x40000000010000],
    [0x2002303000000000, 0x10200440000222, 0x40000000010000], [], [], [], [], [],
    [0x2003303000000000, 0x110400440000222, 0x50000000000000], [], [], [], [], [], [], [], [],
    [0x2004404000000000, 0x330100110000222, 0x60000], [], [], []],
   [[], [], [], [], [], [], [], [], [], [], [], [0x0, 0x40000300000002, 0x0, 0x3], [], [], [],
    [], [0x300000000000, 0x10000400000000, 0x0, 0x2], [], [], [], [], [], [], [],
    [0x400000000000, 0x30000000000002, 0x0, 0x1], [], [], [], [], [0x300000000000, 0x400000002,
    0x0, 0x4], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [],
    [0x400000000000, 0x30000100000002]],
   [[], [], [], [], [], [], [], [], [], [], [0x0, 0x3000002, 0x400000004], [], [], [], [], [],
    [0x30000000000, 0x4000000, 0x200000001], [], [], [], [], [], [0x40000000000, 0x2,
    0x300000003], [], [], [], [], [], [], [], [], [], [0x30000000000, 0x4000002, 0x100000000],
    [], [], [], [], [], [], [], [0x30000000000, 0x4000002, 0x1], [], [], [], [], [], [], [], []]]

/-- Part 0 of the check of the strategy of the refinement: the edges labelled 0. -/
theorem ra290_part0 :
    FastRef.checkPart 7 ra290RefConv ra290RefMask
      (RACert.nth [] ra290RefStrategy 0) 0 = true := by
  decide +kernel

/-- Part 1 of the check of the strategy of the refinement: the edges labelled 1. -/
theorem ra290_part1 :
    FastRef.checkPart 7 ra290RefConv ra290RefMask
      (RACert.nth [] ra290RefStrategy 1) 1 = true := by
  decide +kernel

/-- Part 2 of the check of the strategy of the refinement: the edges labelled 2. -/
theorem ra290_part2 :
    FastRef.checkPart 7 ra290RefConv ra290RefMask
      (RACert.nth [] ra290RefStrategy 2) 2 = true := by
  decide +kernel

/-- Part 3 of the check of the strategy of the refinement: the edges labelled 3. -/
theorem ra290_part3 :
    FastRef.checkPart 7 ra290RefConv ra290RefMask
      (RACert.nth [] ra290RefStrategy 3) 3 = true := by
  decide +kernel

/-- Part 4 of the check of the strategy of the refinement: the edges labelled 4. -/
theorem ra290_part4 :
    FastRef.checkPart 7 ra290RefConv ra290RefMask
      (RACert.nth [] ra290RefStrategy 4) 4 = true := by
  decide +kernel

/-- Part 5 of the check of the strategy of the refinement: the edges labelled 5. -/
theorem ra290_part5 :
    FastRef.checkPart 7 ra290RefConv ra290RefMask
      (RACert.nth [] ra290RefStrategy 5) 5 = true := by
  decide +kernel

/-- Part 6 of the check of the strategy of the refinement: the edges labelled 6. -/
theorem ra290_part6 :
    FastRef.checkPart 7 ra290RefConv ra290RefMask
      (RACert.nth [] ra290RefStrategy 6) 6 = true := by
  decide +kernel

/-- The algebra $290_{3013}$ is representable: the list maps the atoms of the refinement onto its
atoms, and the table is a local strategy for the refinement, which gives a representation on a
countable set. -/
theorem representable_ra290 : Representable (ComplexAlgebra ra290) :=
  IntegralAtom.representable_of_fastRefinement 7 ra290RefConv ra290RefMask
    [0, 2, 4, 1, 1, 3, 3]
    ra290RefStrategy (by decide +kernel) (by decide +kernel)
    (FastRef.allLt_succ ra290_part6 <|
      FastRef.allLt_succ ra290_part5 <|
      FastRef.allLt_succ ra290_part4 <|
      FastRef.allLt_succ ra290_part3 <|
      FastRef.allLt_succ ra290_part2 <|
      FastRef.allLt_succ ra290_part1 <|
      FastRef.allLt_succ ra290_part0 <|
      FastRef.allLt_zero)

end RACatalog.S4N0
