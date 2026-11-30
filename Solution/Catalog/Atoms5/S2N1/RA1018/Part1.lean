/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S2N1.RA1018.Base
public import Solution.Catalog.Atoms5.S2N1.RA1018.Part0

/-!
# The refutation of $1018_{1316}$, part 1
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S2N1.RA1018

open Cslib.RelationAlgebra

/-- The lemmas of part 1. -/
def lemmas1 : List CycleCode.ChunkLemma :=
  [⟨5, 0o311300040114000110410001130200043120, 0, 1, 3, 4, [0o00100032451], [0]⟩,
   ⟨5, 0o411400030114000110410001130200033120, 0, 1, 3, 4, [0o10400154302], [0]⟩,
   ⟨5, 0o313400040344000140410004330200033120, 0, 1, 3, 1, [0o20100314250], [0]⟩,
   ⟨5, 0o433400030133000410410004430200034120, 0, 1, 4, 4, [0o30300415203], [0]⟩,
   ⟨5, 0o314300040144000110310003340200043120, 0, 1, 3, 3, [0o40500514230], [0]⟩,
   ⟨5, 0o434400030133000410410003430200034120, 0, 1, 4, 4, [0o50300415302], [0]⟩,
   ⟨5, 0o441100030341000340110001310200011120, 0, 1, 4, 4, [0o60400450231], [0]⟩,
   ⟨5, 0o444100030344000340410003330200013120, 0, 1, 3, 1, [0o10000034215], [0]⟩,
   ⟨5, 0o113400010443000130410004330200034120, 0, 1, 4, 3, [0o41100314250], [0]⟩,
   ⟨5, 0o143300010144000310310004340200043120, 0, 1, 3, 3, [0o70300415302], [0]⟩,
   ⟨5, 0o413400030134000110430004430200033420, 0, 1, 3, 4, [0o100400154302], [0]⟩]

/-- The networks of the lemmas of part 1 are well formed and occur in no representation. -/
theorem dead1 : ∀ p ∈ lemmas1.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunk _
    (auts := auts)
    (prev :=
      [lemmas0.map (fun l => (l.n, l.code))])
    (refs :=
      [(0, 0), (0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (0, 6), (0, 7), (0, 8)])
    (imports :=
      [(6, 0o314320040142100110144003310110042310400213130),
       (6, 0o311230040334200140441001430410023330100421110),
       (6, 0o443240030431200330144004410110021310400323130),
       (6, 0o313440040332400140432004430110032410400332130),
       (6, 0o313240040343200140133004310110024410400324130),
       (6, 0o444430030342300340432003330310032440100442110),
       (6, 0o114410010312400140112003110410032130400132130),
       (6, 0o331340040432400430342001440410042330100332110),
       (6, 0o344230040444200330441003330410023330400421130)])
    (CycleCode.dead_cons dead0 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S2N1.RA1018
