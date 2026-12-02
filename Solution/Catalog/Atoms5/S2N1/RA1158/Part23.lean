/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S2N1.RA1158.Base
public import Solution.Catalog.Atoms5.S2N1.RA1158.Part22

/-!
# The refutation of $1158_{1316}$, part 23
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S2N1.RA1158

open Cslib.RelationAlgebra

/-- The lemmas of part 23. -/
def lemmas23 : List CycleCode.ChunkLemma :=
  [⟨4, 0o141000010310000340100001110, 0, 1, 2, 2, [0o00100031240, 0o10100031240, 0o11100021340,
    0o20100031240], [0, 1, 2, 3]⟩,
   ⟨4, 0o441000030310000340100001110, 0, 1, 2, 2, [0o30100031042, 0o40100020341, 0o41100030241],
    [0, 1, 2]⟩]

/-- The networks of the lemmas of part 23 are well formed and occur in no representation. -/
theorem dead23 : ∀ p ∈ lemmas23.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunk _
    (auts := auts)
    (prev :=
      [lemmas22.map (fun l => (l.n, l.code))])
    (refs :=
      [(0, 0), (0, 1), (0, 2), (0, 3), (0, 4)])
    (imports :=
      [(5, 0o412100030421000130210002220200011120), (5, 0o413100030421000130210004220200011120),
       (5, 0o413100030421000130410004230200011120), (5, 0o412400030124000110210002220200033120),
       (5, 0o132300010121000410340002240200041320)])
    (CycleCode.dead_cons dead22 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S2N1.RA1158
