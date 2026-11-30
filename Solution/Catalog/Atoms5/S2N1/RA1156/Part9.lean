/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S2N1.RA1156.Base
public import Solution.Catalog.Atoms5.S2N1.RA1156.Part6
public import Solution.Catalog.Atoms5.S2N1.RA1156.Part8

/-!
# The refutation of $1156_{1316}$, part 9
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S2N1.RA1156

open Cslib.RelationAlgebra

/-- The lemmas of part 9. -/
def lemmas9 : List CycleCode.ChunkLemma :=
  [⟨4, 0o244000020220000320100003210, 0, 1, 1, 3, [0o00300034021, 0o10300014032, 0o20000021034,
    0o30200032410, 0o40100013240], [0, 1, 2, 3, 4]⟩,
   ⟨4, 0o311000040420000130400001230, 0, 1, 2, 2, [0o50100020341, 0o60200012403, 0o70300014203,
    0o100100021340, 0o110400042310], [0, 1, 2, 3, 4]⟩,
   ⟨4, 0o143000010410000330100004110, 0, 1, 2, 2, [0o01100010243, 0o120200013420,
    0o130200003421], [0, 1, 2]⟩,
   ⟨4, 0o422000030220000220100002210, 0, 1, 1, 3, [0o140200001432, 0o150000031024,
    0o160200032410], [0, 1, 2]⟩]

/-- The networks of the lemmas of part 9 are well formed and occur in no representation. -/
theorem dead9 : ∀ p ∈ lemmas9.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunk _
    (auts := auts)
    (prev :=
      [lemmas6.map (fun l => (l.n, l.code)),
       lemmas8.map (fun l => (l.n, l.code))])
    (refs :=
      [(1, 1), (1, 2), (1, 3), (1, 4), (1, 5), (1, 6), (1, 8), (1, 10), (1, 7), (1, 9), (1, 11),
       (1, 12), (0, 0), (1, 13), (1, 14)])
    (imports :=
      [(5, 0o142400010123000310210002220200034120), (5, 0o413200030132000110320004440200022220),
       (5, 0o222300020134000210310002440100043110), (5, 0o224400020322000240310003240100032110),
       (5, 0o324100040244000220320003340100013210), (5, 0o241400020123000310210001220200034120),
       (5, 0o324100040124000210240003220100013310), (5, 0o234100020123000410240003220100014310),
       (5, 0o443200030124000310210004220200023120), (5, 0o442200030442000330110002310400022130),
       (5, 0o323100040113000210420004130100014210), (5, 0o421100030214000220420001130400013230),
       (4, 0o422000030220000220400002230), (5, 0o224300020124000210210003220200043120),
       (5, 0o432200030322000440310002240100022110)])
    (CycleCode.dead_cons dead6 <|
      CycleCode.dead_cons dead8 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S2N1.RA1156
