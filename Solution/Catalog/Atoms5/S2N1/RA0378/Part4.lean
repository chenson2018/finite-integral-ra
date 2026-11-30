/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S2N1.RA0378.Base
public import Solution.Catalog.Atoms5.S2N1.RA0378.Part1
public import Solution.Catalog.Atoms5.S2N1.RA0378.Part2
public import Solution.Catalog.Atoms5.S2N1.RA0378.Part3

/-!
# The refutation of $378_{1316}$, part 4
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S2N1.RA378

open Cslib.RelationAlgebra

/-- The lemmas of part 4. -/
def lemmas4 : List CycleCode.ChunkLemma :=
  [⟨5, 0o211200020112000110210001120200022120, 0, 1, 1, 1, [0o00000043125, 0o10400050241,
    0o20000403125, 0o10400050231, 0o20000304125, 0o30000430125, 0o10400051320, 0o10400051420,
    0o40400051320, 0o50200043520, 0o60300045102, 0o60300035102], [0, 1, 2, 3, 1, 3, 4, 1, 5, 6, 6,
    7, 8, 9, 10, 11, 10]⟩,
   ⟨5, 0o212100020211000120110002110400011130, 0, 1, 4, 2, [0o10200024531, 0o70100143250], [0,
    1]⟩,
   ⟨5, 0o211200020112000110310001140200022120, 0, 1, 1, 1, [0o100000104325, 0o110100410352,
    0o120000410325, 0o110100310452, 0o50400054213, 0o130100431052, 0o120000310425, 0o130100341052,
    0o140100431052, 0o50100043250, 0o60400052041, 0o150100000452, 0o60400052031, 0o150100000352,
    0o150000000125], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 10, 11, 13, 13, 11, 14, 14, 14,
    14]⟩]

/-- The networks of the lemmas of part 4 are well formed and occur in no representation. -/
theorem dead4 : ∀ p ∈ lemmas4.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunk _
    (auts := auts)
    (prev :=
      [lemmas1.map (fun l => (l.n, l.code)),
       lemmas2.map (fun l => (l.n, l.code)),
       lemmas3.map (fun l => (l.n, l.code))])
    (refs :=
      [(2, 0), (0, 0), (2, 1), (2, 2), (0, 2), (0, 1), (0, 3), (2, 5), (2, 6), (2, 7), (2, 8),
       (2, 9), (2, 10), (1, 0)])
    (imports :=
      [(6, 0o222110020211100220111002110210011120100111110),
       (5, 0o112100010122000110120002210100012210),
       (6, 0o221140020221100220111001210210011120100311110),
       (6, 0o221140020211400220211001120210011120100331110),
       (5, 0o122100010122000210120002210100012210), (5, 0o211200020112000110310001140100022110),
       (5, 0o412100030113000110220002120100014210),
       (6, 0o211240020214100120211001120110023110300311140),
       (6, 0o211410020221100120211001220110031110100111110),
       (6, 0o122210010211400220211002120110021110100131110),
       (6, 0o122140010214100220211002120110013110100311110),
       (6, 0o212410020122100110214002220110032110100113110),
       (6, 0o212410020124100110214002220110033110100113110), (4, 0o211000020410000130400001130)])
    (CycleCode.dead_cons dead1 <|
      CycleCode.dead_cons dead2 <|
      CycleCode.dead_cons dead3 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S2N1.RA378
