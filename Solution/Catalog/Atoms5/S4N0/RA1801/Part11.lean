/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S4N0.RA1801.Base
public import Solution.Catalog.Atoms5.S4N0.RA1801.Part10

/-!
# The refutation of $1801_{3013}$, part 11
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S4N0.RA1801

open Cslib.RelationAlgebra

/-- The lemmas of part 11. -/
def lemmas11 : List CycleCode.ChunkLemma :=
  [⟨4, 0o121000010210000220200001120, 0, 1, 1, 3, [0o00400043120], [0]⟩,
   ⟨4, 0o131000010210000320200001120, 0, 1, 1, 4, [0o10400043120], [0]⟩]

/-- The networks of the lemmas of part 11 are well formed and occur in no representation. -/
theorem dead11 : ∀ p ∈ lemmas11.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunk _
    (auts := auts)
    (prev :=
      [lemmas10.map (fun l => (l.n, l.code))])
    (refs :=
      [(0, 0), (0, 1)])
    (imports :=
      [(5, 0o131100010211000320220001120100011210), (5, 0o141100010311000430220001120100011210)])
    (CycleCode.dead_cons dead10 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S4N0.RA1801
