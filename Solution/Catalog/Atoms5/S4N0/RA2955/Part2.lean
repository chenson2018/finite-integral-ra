/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S4N0.RA2955.Base
public import Solution.Catalog.Atoms5.S4N0.RA2955.Part1

/-!
# The refutation of $2955_{3013}$, part 2
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S4N0.RA2955

open Cslib.RelationAlgebra

/-- The lemmas of part 2. -/
def lemmas2 : List CycleCode.ChunkLemma :=
  [⟨4, 0o141000010340000430100001410, 0, 1, 4, 4, [0o00200012403], [0]⟩,
   ⟨4, 0o143000010430000440100003310, 0, 1, 4, 4, [], []⟩,
   ⟨4, 0o144000010440000440100004410, 0, 1, 3, 4, [], []⟩]

/-- The networks of the lemmas of part 2 are well formed and occur in no representation. -/
theorem dead2 : ∀ p ∈ lemmas2.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunk _
    (auts := auts)
    (prev :=
      [lemmas1.map (fun l => (l.n, l.code))])
    (refs :=
      [(0, 1)])
    (imports :=
      [(5, 0o341400030141000410430001440100041310)])
    (CycleCode.dead_cons dead1 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S4N0.RA2955
