/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S2N1.RA0686.Base
public import Solution.Catalog.Atoms5.S2N1.RA0686.Part1

/-!
# The refutation of $686_{1316}$, part 2
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S2N1.RA686

open Cslib.RelationAlgebra

/-- The lemmas of part 2. -/
def lemmas2 : List CycleCode.ChunkLemma :=
  [⟨4, 0o121000010210000220200001120, 0, 1, 3, 4, [0o00300034210, 0o10300034210], [0, 1]⟩,
   ⟨4, 0o121000010210000220400001130, 0, 1, 1, 4, [0o20100031240, 0o30000023014, 0o30000032014],
    [0, 1, 2]⟩]

/-- The networks of the lemmas of part 2 are well formed and occur in no representation. -/
theorem dead2 : ∀ p ∈ lemmas2.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunk _
    (auts := auts)
    (prev :=
      [lemmas1.map (fun l => (l.n, l.code))])
    (refs :=
      [(0, 0), (0, 1), (0, 2), (0, 3)])
    (imports :=
      [(5, 0o112100010144000110210002320200013120), (5, 0o212100020244000120210002320200013120),
       (5, 0o211100020234000120110001410100013110), (5, 0o112100010123000110310002240300014140)])
    (CycleCode.dead_cons dead1 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S2N1.RA686
