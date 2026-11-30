/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S2N1.RA0378.Base
public import Solution.Catalog.Atoms5.S2N1.RA0378.Part1
public import Solution.Catalog.Atoms5.S2N1.RA0378.Part3
public import Solution.Catalog.Atoms5.S2N1.RA0378.Part4
public import Solution.Catalog.Atoms5.S2N1.RA0378.Part5

/-!
# The refutation of $378_{1316}$, part 6
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S2N1.RA378

open Cslib.RelationAlgebra

/-- The lemmas of part 6. -/
def lemmas6 : List CycleCode.ChunkLemma :=
  [⟨5, 0o211200020121000110220001220200021220, 0, 1, 1, 1, [0o00000104325, 0o10400053241,
    0o20000031245, 0o10400054230, 0o30200021540, 0o30200020531, 0o20000040235, 0o40200021540,
    0o10200041532, 0o50400053241, 0o50400054230, 0o60500514230, 0o20000004325, 0o70300045132,
    0o70300035042, 0o100100431052], [0, 1, 2, 3, 4, 5, 6, 4, 7, 8, 9, 10, 11, 12, 13, 14, 15]⟩]

/-- The networks of the lemmas of part 6 are well formed and occur in no representation. -/
theorem dead6 : ∀ p ∈ lemmas6.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunk _
    (auts := auts)
    (prev :=
      [lemmas1.map (fun l => (l.n, l.code)),
       lemmas3.map (fun l => (l.n, l.code)),
       lemmas4.map (fun l => (l.n, l.code)),
       lemmas5.map (fun l => (l.n, l.code))])
    (refs :=
      [(3, 0), (0, 0), (2, 1), (2, 0), (2, 2), (0, 2), (1, 3), (0, 3), (1, 4)])
    (imports :=
      [(6, 0o212210020212100120211002120110022110100111110),
       (5, 0o112100010122000110120002210100012210), (5, 0o212100020211000120110002110400011130),
       (5, 0o211200020112000110210001120200022120), (5, 0o211200020112000110310001140200022120),
       (5, 0o122100010122000210120002210100012210),
       (6, 0o122210010122200210122002210120022210100122210),
       (5, 0o412100030113000110220002120100014210),
       (6, 0o212410020214100120212002120120033110300112240)])
    (CycleCode.dead_cons dead1 <|
      CycleCode.dead_cons dead3 <|
      CycleCode.dead_cons dead4 <|
      CycleCode.dead_cons dead5 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S2N1.RA378
