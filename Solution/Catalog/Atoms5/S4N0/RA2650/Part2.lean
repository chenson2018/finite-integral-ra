/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S4N0.RA2650.Base
public import Solution.Catalog.Atoms5.S4N0.RA2650.Part1

/-!
# The refutation of $2650_{3013}$, part 2
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S4N0.RA2650

open Cslib.RelationAlgebra

/-- The lemmas of part 2. -/
def lemmas2 : List CycleCode.ChunkLemma :=
  [⟨4, 0o411000040110000110100001110, 0, 1, 3, 4, [0o00100031042, 0o00100021043], [0, 1]⟩,
   ⟨4, 0o433000040110000310100003110, 0, 1, 1, 4, [0o00000012034, 0o10100031042], [0, 1]⟩,
   ⟨4, 0o333000030110000310100003110, 0, 1, 2, 4, [0o20300034102, 0o30100031240], [0, 1]⟩]

/-- The networks of the lemmas of part 2 are well formed and occur in no representation. -/
theorem dead2 : ∀ p ∈ lemmas2.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunk _
    (auts := auts)
    (prev :=
      [lemmas1.map (fun l => (l.n, l.code))])
    (refs :=
      [(0, 0), (0, 1), (0, 2), (0, 3)])
    (imports :=
      [(5, 0o113400010141000110310003430200041120), (5, 0o334400030141000310110004410200041120),
       (5, 0o433300040421000340110003210100031110), (5, 0o331300030141000310310001430200031120)])
    (CycleCode.dead_cons dead1 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S4N0.RA2650
