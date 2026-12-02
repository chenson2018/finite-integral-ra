/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S2N1.RA1268.Base
public import Solution.Catalog.Atoms5.S2N1.RA1268.Part8
public import Solution.Catalog.Atoms5.S2N1.RA1268.Part12
public import Solution.Catalog.Atoms5.S2N1.RA1268.Part18
public import Solution.Catalog.Atoms5.S2N1.RA1268.Part20
public import Solution.Catalog.Atoms5.S2N1.RA1268.Part22
public import Solution.Catalog.Atoms5.S2N1.RA1268.Part31
public import Solution.Catalog.Atoms5.S2N1.RA1268.Part34
public import Solution.Catalog.Atoms5.S2N1.RA1268.Part36

/-!
# The refutation of $1268_{1316}$, part 37
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S2N1.RA1268

open Cslib.RelationAlgebra

/-- The lemmas of part 37. -/
def lemmas37 : List CycleCode.ChunkLemma :=
  [⟨5, 0o322400040142000210230002320200032420, 0, 1, 2, 2, [0o00300005421, 0o10500541203,
    0o20500542130, 0o30300005431, 0o40400051203, 0o50000401325, 0o60100024153, 0o70500512043,
    0o100500541203], [0, 1, 2, 3, 4, 4, 5, 6, 7, 3, 8]⟩,
   ⟨5, 0o224100020223000220230003220200014420, 0, 1, 2, 2, [0o00300005321, 0o50400352041,
    0o50400253041], [0, 0, 1, 2]⟩,
   ⟨5, 0o423200030222000220220004220400022230, 0, 1, 1, 2, [0o40000032015, 0o110400054021,
    0o120000340215, 0o130100243051], [0, 0, 1, 2, 3]⟩,
   ⟨5, 0o322200040232000220320002440300022240, 0, 1, 4, 2, [0o140200032501, 0o150300215034], [0,
    1]⟩]

/-- The networks of the lemmas of part 37 are well formed and occur in no representation. -/
theorem dead37 : ∀ p ∈ lemmas37.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunk _
    (auts := auts)
    (prev :=
      [lemmas8.map (fun l => (l.n, l.code)),
       lemmas12.map (fun l => (l.n, l.code)),
       lemmas18.map (fun l => (l.n, l.code)),
       lemmas20.map (fun l => (l.n, l.code)),
       lemmas22.map (fun l => (l.n, l.code)),
       lemmas31.map (fun l => (l.n, l.code)),
       lemmas34.map (fun l => (l.n, l.code)),
       lemmas36.map (fun l => (l.n, l.code))])
    (refs :=
      [(2, 0), (4, 1), (3, 0), (1, 0), (0, 2), (7, 0), (5, 0), (4, 0), (3, 1), (6, 0), (7, 2),
       (7, 1), (6, 1), (7, 3)])
    (imports :=
      [(4, 0o222000020220000220200002220), (6, 0o422240030224300220223002220310023240200344120),
       (6, 0o322420040223400220213002220320034140200234220), (4, 0o232000020320000440400002230),
       (5, 0o222300020223000220310002240200044120),
       (6, 0o423220030224200220322004240120023210400222230),
       (5, 0o224100020223000220230003220400014430),
       (6, 0o232440020222300420321002240320032240300341240),
       (6, 0o423230030224300220223004220310023240200444120),
       (5, 0o114200010223000120230003220200024420),
       (6, 0o322240040223400220231002220230024420200331420),
       (6, 0o222420020421300230232002220130031410200242420),
       (5, 0o212300020123000110320002240400044230),
       (6, 0o322220040234200220322002440220023220400222230)])
    (CycleCode.dead_cons dead8 <|
      CycleCode.dead_cons dead12 <|
      CycleCode.dead_cons dead18 <|
      CycleCode.dead_cons dead20 <|
      CycleCode.dead_cons dead22 <|
      CycleCode.dead_cons dead31 <|
      CycleCode.dead_cons dead34 <|
      CycleCode.dead_cons dead36 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S2N1.RA1268
