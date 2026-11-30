/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S2N1.RA1018.Base
public import Solution.Catalog.Atoms5.S2N1.RA1018.Part1

/-!
# The refutation of $1018_{1316}$, part 2
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S2N1.RA1018

open Cslib.RelationAlgebra

/-- The lemmas of part 2. -/
def lemmas2 : List CycleCode.ChunkLemma :=
  [⟨6, 0o241230020432100330141001410110022310100411110, 0, 1, 4, 4, [0o00300006245,
    0o10400060245, 0o20300036051, 0o30400063054], [0, 1, 2, 3]⟩,
   ⟨6, 0o431220030113400410113001110410024130200234120, 0, 1, 3, 4, [0o40300046301,
    0o00300026351, 0o20300046210], [0, 1, 2]⟩,
   ⟨6, 0o111220010411400130114001110430021130200233420, 0, 1, 3, 4, [0o50300046315,
    0o60300046301, 0o20300026401, 0o20300026301], [0, 1, 2, 3, 2]⟩,
   ⟨6, 0o131410010431100430212001420120031110100112210, 0, 1, 2, 4, [0o01000015426,
    0o11000051426, 0o70100054163], [0, 1, 2]⟩,
   ⟨6, 0o311410040221300120234001220110031410100143110, 0, 1, 4, 4, [0o71100041065,
    0o50400061532, 0o70100050164], [0, 1, 2]⟩]

/-- The networks of the lemmas of part 2 are well formed and occur in no representation. -/
theorem dead2 : ∀ p ∈ lemmas2.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunk _
    (auts := auts)
    (prev :=
      [lemmas1.map (fun l => (l.n, l.code))])
    (refs :=
      [(0, 1), (0, 0), (0, 2), (0, 3), (0, 4), (0, 6), (0, 7), (0, 9)])
    (imports :=
      [(5, 0o411400030114000110410001130200033120), (5, 0o311300040114000110410001130200043120),
       (5, 0o313400040344000140410004330200033120), (5, 0o433400030133000410410004430200034120),
       (5, 0o314300040144000110310003340200043120), (5, 0o441100030341000340110001310200011120),
       (5, 0o444100030344000340410003330200013120), (5, 0o143300010144000310310004340200043120)])
    (CycleCode.dead_cons dead1 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S2N1.RA1018
