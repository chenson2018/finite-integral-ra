/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S2N1.RA1018.Base
public import Solution.Catalog.Atoms5.S2N1.RA1018.Part4
public import Solution.Catalog.Atoms5.S2N1.RA1018.Part11

/-!
# The refutation of $1018_{1316}$, part 12
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S2N1.RA1018

open Cslib.RelationAlgebra

/-- The lemmas of part 12. -/
def lemmas12 : List CycleCode.ChunkLemma :=
  [⟨4, 0o411000030210000120100001110, 0, 1, 3, 2, [0o00300024103, 0o10300034210], [0, 1]⟩,
   ⟨4, 0o234000020110000410100003110, 0, 1, 4, 4, [0o20300004012, 0o30300014230], [0, 1]⟩]

/-- The networks of the lemmas of part 12 are well formed and occur in no representation. -/
theorem dead12 : ∀ p ∈ lemmas12.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunk _
    (auts := auts)
    (prev :=
      [lemmas4.map (fun l => (l.n, l.code)),
       lemmas11.map (fun l => (l.n, l.code))])
    (refs :=
      [(1, 0), (1, 1), (0, 0), (1, 2)])
    (imports :=
      [(5, 0o221300020241000220110001310100041110), (5, 0o441100030224000320210001220100013110),
       (4, 0o341000040110000310100001110), (5, 0o314100040223000120210003220400014130)])
    (CycleCode.dead_cons dead4 <|
      CycleCode.dead_cons dead11 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S2N1.RA1018
