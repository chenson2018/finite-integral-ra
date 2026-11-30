/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S2N1.RA1019.Base
public import Solution.Catalog.Atoms5.S2N1.RA1019.Part33

/-!
# The refutation of $1019_{1316}$, part 34
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S2N1.RA1019

open Cslib.RelationAlgebra

/-- The lemmas of part 34. -/
def lemmas34 : List CycleCode.ChunkLemma :=
  [⟨4, 0o224000020210000220100003110, 0, 1, 4, 2, [0o00400042130], [0]⟩]

/-- The networks of the lemmas of part 34 are well formed and occur in no representation. -/
theorem dead34 : ∀ p ∈ lemmas34.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunk _
    (auts := auts)
    (prev :=
      [lemmas33.map (fun l => (l.n, l.code))])
    (refs :=
      [(0, 0)])
    (imports :=
      [(5, 0o222300020221000220210002220400041130)])
    (CycleCode.dead_cons dead33 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S2N1.RA1019
