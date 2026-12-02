/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S4N0.RA0671.Base
public import Solution.Catalog.Atoms5.S4N0.RA0671.Part11

/-!
# The refutation of $671_{3013}$, part 12
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S4N0.RA671

open Cslib.RelationAlgebra

/-- The lemmas of part 12. -/
def lemmas12 : List CycleCode.ChunkLemma :=
  [⟨5, 0o334400030244000320440004440200044420, 0, 1, 1, 2, [0o00000432105], [0]⟩,
   ⟨5, 0o324400030244000220440004440200044420, 0, 1, 1, 2, [0o10000432105], [0]⟩]

/-- The networks of the lemmas of part 12 are well formed and occur in no representation. -/
theorem dead12 : ∀ p ∈ lemmas12.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunk _
    (auts := auts)
    (prev :=
      [lemmas11.map (fun l => (l.n, l.code))])
    (refs :=
      [(0, 0), (0, 1)])
    (imports :=
      [(6, 0o334410030244100320441004440220044420100111210),
       (6, 0o324410030244100220441004440220044420100111210)])
    (CycleCode.dead_cons dead11 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S4N0.RA671
