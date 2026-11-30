/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S2N1.RA0361.Base
public import Solution.Catalog.Atoms5.S2N1.RA0361.Part3

/-!
# The refutation of $361_{1316}$, part 4
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S2N1.RA361

open Cslib.RelationAlgebra

/-- The lemmas of part 4. -/
def lemmas4 : List CycleCode.ChunkLemma :=
  [⟨4, 0o421000030210000220100001110, 0, 1, 2, 1, [0o00400040132, 0o10300014032, 0o20300004132],
    [0, 1, 2]⟩,
   ⟨4, 0o241000020310000340100001110, 0, 1, 2, 2, [0o30100031240, 0o40100031240, 0o50100012043],
    [0, 1, 2]⟩]

/-- The networks of the lemmas of part 4 are well formed and occur in no representation. -/
theorem dead4 : ∀ p ∈ lemmas4.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunk _
    (auts := auts)
    (prev :=
      [lemmas3.map (fun l => (l.n, l.code))])
    (refs :=
      [(0, 0), (0, 1), (0, 2), (0, 3), (0, 4), (0, 5)])
    (imports :=
      [(5, 0o211100020111000110220001120400011230), (5, 0o112200010221000120110002210400021130),
       (5, 0o211100020122000110220001220400012230), (5, 0o422100030421000230110002210200011120),
       (5, 0o422100030421000230210002220200011120), (5, 0o412300030122000110210002220400042130)])
    (CycleCode.dead_cons dead3 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S2N1.RA361
