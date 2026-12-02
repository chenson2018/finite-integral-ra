/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S4N0.RA2936.Base
public import Solution.Catalog.Atoms5.S4N0.RA2936.Part44

/-!
# The refutation of $2936_{3013}$, part 45
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S4N0.RA2936

open Cslib.RelationAlgebra

/-- The lemmas of part 45. -/
def lemmas45 : List CycleCode.ChunkLemma :=
  [⟨3, 0o310000030200000120, 0, 1, 3, 3, [0o00300003120, 0o10100001230], [0, 1]⟩]

/-- The networks of the lemmas of part 45 are well formed and occur in no representation. -/
theorem dead45 : ∀ p ∈ lemmas45.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunk _
    (auts := auts)
    (prev :=
      [lemmas44.map (fun l => (l.n, l.code))])
    (refs :=
      [(0, 0), (0, 1)])
    (imports :=
      [(4, 0o323000030320000230100003210), (4, 0o332000030310000330300002130)])
    (CycleCode.dead_cons dead44 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S4N0.RA2936
