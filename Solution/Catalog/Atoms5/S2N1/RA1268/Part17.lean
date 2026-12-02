/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S2N1.RA1268.Base
public import Solution.Catalog.Atoms5.S2N1.RA1268.Part8
public import Solution.Catalog.Atoms5.S2N1.RA1268.Part11
public import Solution.Catalog.Atoms5.S2N1.RA1268.Part14
public import Solution.Catalog.Atoms5.S2N1.RA1268.Part16

/-!
# The refutation of $1268_{1316}$, part 17
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S2N1.RA1268

open Cslib.RelationAlgebra

/-- The lemmas of part 17. -/
def lemmas17 : List CycleCode.ChunkLemma :=
  [⟨5, 0o422200030422000230220002220200022220, 0, 1, 2, 3, [0o00000042015, 0o10200243510,
    0o20100034251, 0o30500501234], [0, 1, 2, 3]⟩,
   ⟨5, 0o224200020232000220320003440200022220, 0, 1, 2, 2, [0o40400054320, 0o00100032054,
    0o00000032045, 0o00000042035, 0o50100124053, 0o00000043025, 0o50100134052], [0, 1, 2, 3, 4, 5,
    6]⟩,
   ⟨5, 0o222300020223000220310002240400044130, 0, 1, 2, 2, [0o60300045312], [0]⟩]

/-- The networks of the lemmas of part 17 are well formed and occur in no representation. -/
theorem dead17 : ∀ p ∈ lemmas17.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunk _
    (auts := auts)
    (prev :=
      [lemmas8.map (fun l => (l.n, l.code)),
       lemmas11.map (fun l => (l.n, l.code)),
       lemmas14.map (fun l => (l.n, l.code)),
       lemmas16.map (fun l => (l.n, l.code))])
    (refs :=
      [(0, 3), (2, 0), (3, 0), (3, 1), (1, 1), (3, 2), (3, 3)])
    (imports :=
      [(5, 0o222200020222000220220002220400022230),
       (6, 0o232220020432200430222002420320022240200222220),
       (6, 0o222220020343200240232002320220024420300222240),
       (6, 0o234440020222200420222003220320032240300322240),
       (5, 0o222200020222000220220002220200022220),
       (6, 0o432240030222200420232002220220022420300322240),
       (6, 0o424310030222200220223003220220042220400124230)])
    (CycleCode.dead_cons dead8 <|
      CycleCode.dead_cons dead11 <|
      CycleCode.dead_cons dead14 <|
      CycleCode.dead_cons dead16 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S2N1.RA1268
