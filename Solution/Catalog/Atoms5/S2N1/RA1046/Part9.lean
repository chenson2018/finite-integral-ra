/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S2N1.RA1046.Base
public import Solution.Catalog.Atoms5.S2N1.RA1046.Part6
public import Solution.Catalog.Atoms5.S2N1.RA1046.Part8

/-!
# The refutation of $1046_{1316}$, part 9
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S2N1.RA1046

open Cslib.RelationAlgebra

/-- The lemmas of part 9. -/
def lemmas9 : List CycleCode.ChunkLemma :=
  [⟨4, 0o111000010410000130100001110, 0, 1, 4, 2, [0o00100032041, 0o10100020341, 0o20200002413,
    0o30300004213, 0o40200003421, 0o50200003421], [0, 1, 2, 3, 4, 5]⟩,
   ⟨4, 0o141000010210000320100001110, 0, 1, 4, 2, [0o10000003214, 0o60300004312], [0, 1]⟩,
   ⟨4, 0o141000010310000340100001110, 0, 1, 4, 2, [0o20100030142, 0o70000032014, 0o100200031420,
    0o110200002413], [0, 1, 2, 3]⟩]

/-- The networks of the lemmas of part 9 are well formed and occur in no representation. -/
theorem dead9 : ∀ p ∈ lemmas9.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunk _
    (auts := auts)
    (prev :=
      [lemmas6.map (fun l => (l.n, l.code)),
       lemmas8.map (fun l => (l.n, l.code))])
    (refs :=
      [(1, 0), (1, 2), (1, 4), (1, 1), (1, 3), (1, 5), (1, 6), (1, 7), (1, 8), (0, 2)])
    (imports :=
      [(5, 0o111100010114000110410001130200013120), (5, 0o111400010141000110210001320200031120),
       (5, 0o141100010141000310240001320100011310), (5, 0o411100030421000130410001230100011110),
       (5, 0o141100010211000320420001130400011230), (5, 0o141100010311000340420001130400011230),
       (5, 0o411100030421000130410001230200011120), (5, 0o114300010131000110140003410200041320),
       (5, 0o411100030241000120430001330100011410), (4, 0o331000040240000420300001340)])
    (CycleCode.dead_cons dead6 <|
      CycleCode.dead_cons dead8 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S2N1.RA1046
