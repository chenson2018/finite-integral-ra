/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S4N0.RA2739.Base
public import Solution.Catalog.Atoms5.S4N0.RA2739.Part72

/-!
# The refutation of $2739_{3013}$, part 73
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S4N0.RA2739

open Cslib.RelationAlgebra

/-- The lemmas of part 73. -/
def lemmas73 : List CycleCode.ChunkLemma :=
  [⟨1, 0o0, 0, 0, 1, 1, [0o00100000010], [0]⟩]

/-- The networks of the lemmas of part 73 are well formed and occur in no representation. -/
theorem dead73 : ∀ p ∈ lemmas73.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunk _
    (auts := auts)
    (prev :=
      [lemmas72.map (fun l => (l.n, l.code))])
    (refs :=
      [(0, 0)])
    (imports :=
      [(2, 0o100000010)])
    (CycleCode.dead_cons dead72 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S4N0.RA2739
