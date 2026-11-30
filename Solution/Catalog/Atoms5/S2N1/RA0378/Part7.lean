/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S2N1.RA0378.Base
public import Solution.Catalog.Atoms5.S2N1.RA0378.Part4
public import Solution.Catalog.Atoms5.S2N1.RA0378.Part6

/-!
# The refutation of $378_{1316}$, part 7
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S2N1.RA378

open Cslib.RelationAlgebra

/-- The lemmas of part 7. -/
def lemmas7 : List CycleCode.ChunkLemma :=
  [⟨6, 0o114220010232100120431003430240022420100211310, 0, 1, 2, 1, [0o00100014065], [0]⟩,
   ⟨6, 0o123310010142200210421004330240042220100121310, 0, 1, 2, 1, [0o10000040536,
    0o00100013064], [0, 1]⟩,
   ⟨6, 0o332430040122200410221002220340032240100421310, 0, 1, 2, 1, [0o00100013064], [0, 0]⟩,
   ⟨6, 0o413210030423300130422004230240024220100142310, 0, 1, 2, 1, [0o10400060513,
    0o00100015063], [0, 1]⟩]

/-- The networks of the lemmas of part 7 are well formed and occur in no representation. -/
theorem dead7 : ∀ p ∈ lemmas7.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunk _
    (auts := auts)
    (prev :=
      [lemmas4.map (fun l => (l.n, l.code)),
       lemmas6.map (fun l => (l.n, l.code))])
    (refs :=
      [(1, 0), (0, 0)])
    (imports :=
      [(5, 0o211200020121000110220001220200021220), (5, 0o211200020112000110210001120200022120)])
    (CycleCode.dead_cons dead4 <|
      CycleCode.dead_cons dead6 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S2N1.RA378
