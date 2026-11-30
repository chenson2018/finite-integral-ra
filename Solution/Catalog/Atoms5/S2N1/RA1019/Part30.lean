/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S2N1.RA1019.Base
public import Solution.Catalog.Atoms5.S2N1.RA1019.Part4
public import Solution.Catalog.Atoms5.S2N1.RA1019.Part29

/-!
# The refutation of $1019_{1316}$, part 30
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S2N1.RA1019

open Cslib.RelationAlgebra

/-- The lemmas of part 30. -/
def lemmas30 : List CycleCode.ChunkLemma :=
  [⟨4, 0o211000020110000110400001130, 0, 1, 1, 4, [0o00400043210, 0o10200002410], [0, 1]⟩]

/-- The networks of the lemmas of part 30 are well formed and occur in no representation. -/
theorem dead30 : ∀ p ∈ lemmas30.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunk _
    (auts := auts)
    (prev :=
      [lemmas4.map (fun l => (l.n, l.code)),
       lemmas29.map (fun l => (l.n, l.code))])
    (refs :=
      [(1, 0), (0, 0)])
    (imports :=
      [(5, 0o224100020211000220110003110400011130), (4, 0o411000030410000130400001130)])
    (CycleCode.dead_cons dead4 <|
      CycleCode.dead_cons dead29 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S2N1.RA1019
