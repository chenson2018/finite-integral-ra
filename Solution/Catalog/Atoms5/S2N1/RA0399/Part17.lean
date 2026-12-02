/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S2N1.RA0399.Base
public import Solution.Catalog.Atoms5.S2N1.RA0399.Part14
public import Solution.Catalog.Atoms5.S2N1.RA0399.Part16

/-!
# The refutation of $399_{1316}$, part 17
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S2N1.RA399

open Cslib.RelationAlgebra

/-- The lemmas of part 17. -/
def lemmas17 : List CycleCode.ChunkLemma :=
  [⟨5, 0o342100040221000320110002210200011120, 0, 1, 2, 1, [0o00500541032, 0o10100413052], [0,
    1]⟩,
   ⟨5, 0o122400010221000220110002210200031120, 0, 1, 2, 1, [0o20300205314, 0o30500531240], [0,
    1]⟩]

/-- The networks of the lemmas of part 17 are well formed and occur in no representation. -/
theorem dead17 : ∀ p ∈ lemmas17.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunk _
    (auts := auts)
    (prev :=
      [lemmas14.map (fun l => (l.n, l.code)),
       lemmas16.map (fun l => (l.n, l.code))])
    (refs :=
      [(0, 0), (1, 0), (0, 2), (1, 1)])
    (imports :=
      [(6, 0o112240010213400120221002120110024210200331120),
       (6, 0o231240020221100420122001210210021220400312130),
       (6, 0o122120010212300220113002110210012120200244120),
       (6, 0o214220020221100120122003210210021220400212130)])
    (CycleCode.dead_cons dead14 <|
      CycleCode.dead_cons dead16 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S2N1.RA399
