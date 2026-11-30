/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S2N1.RA1018.Base
public import Solution.Catalog.Atoms5.S2N1.RA1018.Part4
public import Solution.Catalog.Atoms5.S2N1.RA1018.Part10

/-!
# The refutation of $1018_{1316}$, part 11
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S2N1.RA1018

open Cslib.RelationAlgebra

/-- The lemmas of part 11. -/
def lemmas11 : List CycleCode.ChunkLemma :=
  [⟨5, 0o221300020241000220110001310100041110, 0, 1, 3, 3, [0o00300005102, 0o10400451032], [0, 0,
    0, 0, 1]⟩,
   ⟨5, 0o441100030224000320210001220100013110, 0, 1, 4, 2, [0o20400253140, 0o30300315240], [0,
    1]⟩,
   ⟨5, 0o314100040223000120210003220400014130, 0, 1, 3, 2, [0o31200123504, 0o40500524031], [0,
    1]⟩]

/-- The networks of the lemmas of part 11 are well formed and occur in no representation. -/
theorem dead11 : ∀ p ∈ lemmas11.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunk _
    (auts := auts)
    (prev :=
      [lemmas4.map (fun l => (l.n, l.code)),
       lemmas10.map (fun l => (l.n, l.code))])
    (refs :=
      [(0, 0), (1, 0), (1, 1), (1, 2), (1, 3)])
    (imports :=
      [(4, 0o341000040110000310100001110), (6, 0o213220020342200140131004310110022410200221120),
       (6, 0o222310020221300220234002220110041410100143110),
       (6, 0o222340020221100220243002220310041340100314110),
       (6, 0o234220020112200410134003110430022430200223420)])
    (CycleCode.dead_cons dead4 <|
      CycleCode.dead_cons dead10 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S2N1.RA1018
