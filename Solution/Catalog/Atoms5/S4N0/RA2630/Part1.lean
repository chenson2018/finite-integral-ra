/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S4N0.RA2630.Base
public import Solution.Catalog.Atoms5.S4N0.RA2630.Part0

/-!
# The refutation of $2630_{3013}$, part 1
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S4N0.RA2630

open Cslib.RelationAlgebra

/-- The lemmas of part 1. -/
def lemmas1 : List CycleCode.ChunkLemma :=
  [⟨5, 0o414300040434000140430004340200034320, 0, 1, 3, 3, [0o00200042513], [0]⟩,
   ⟨5, 0o414100040414000140410004140200014120, 0, 1, 1, 1, [0o10500542031], [0]⟩]

/-- The networks of the lemmas of part 1 are well formed and occur in no representation. -/
theorem dead1 : ∀ p ∈ lemmas1.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunk _
    (auts := auts)
    (prev :=
      [lemmas0.map (fun l => (l.n, l.code))])
    (refs :=
      [(0, 0), (0, 3)])
    (imports :=
      [(6, 0o333240030114400310144003110320024430300444230),
       (6, 0o331210030114400310144001110420024440100144210)])
    (CycleCode.dead_cons dead0 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S4N0.RA2630
