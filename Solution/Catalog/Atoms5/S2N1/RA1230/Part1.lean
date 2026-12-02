/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S2N1.RA1230.Base
public import Solution.Catalog.Atoms5.S2N1.RA1230.Part0

/-!
# The refutation of $1230_{1316}$, part 1
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S2N1.RA1230

open Cslib.RelationAlgebra

/-- The lemmas of part 1. -/
def lemmas1 : List CycleCode.ChunkLemma :=
  [⟨6, 0o334210040442100430241003320210022320300111140, 0, 1, 1, 3, [0o01200125603], [0]⟩,
   ⟨6, 0o331420040312400440122001110220032220100232210, 0, 1, 4, 2, [0o10400562301,
    0o21500653210], [0, 1, 1]⟩,
   ⟨6, 0o231240020314200440122001110220023220100322210, 0, 1, 2, 3, [0o10400562310,
    0o21500653201], [0, 1, 0, 1]⟩]

/-- The networks of the lemmas of part 1 are well formed and occur in no representation. -/
theorem dead1 : ∀ p ∈ lemmas1.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunk _
    (auts := auts)
    (prev :=
      [lemmas0.map (fun l => (l.n, l.code))])
    (refs :=
      [(0, 4), (0, 23), (0, 24)])
    (imports :=
      [(6, 0o113440010412100130124004110240032220200313320),
       (6, 0o113240010413200130122004110220024220100322210),
       (6, 0o123140010423100230211004220110014110200311120)])
    (CycleCode.dead_cons dead0 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S2N1.RA1230
