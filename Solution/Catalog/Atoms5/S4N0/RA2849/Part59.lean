/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S4N0.RA2849.Base
public import Solution.Catalog.Atoms5.S4N0.RA2849.Part56

/-!
# The refutation of $2849_{3013}$, part 59
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S4N0.RA2849

open Cslib.RelationAlgebra

/-- The lemmas of part 59. -/
def lemmas59 : List CycleCode.ChunkLemma :=
  [⟨7, 0o431114040432230340433101340443012340140123410204313420, 0, 1, 3, 3, [0o00200050716,
    0o10400075061], [0, 1, 0, 1]⟩]

/-- The networks of the lemmas of part 59 are well formed and occur in no representation. -/
theorem dead59 : ∀ p ∈ lemmas59.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunk _
    (auts := auts)
    (prev :=
      [lemmas56.map (fun l => (l.n, l.code))])
    (refs :=
      [(0, 0), (0, 1)])
    (imports :=
      [(5, 0o332400030324000330320002230100044210), (5, 0o334300030342000330420004440100032210)])
    (CycleCode.dead_cons dead56 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S4N0.RA2849
