/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S4N0.RA2936.Base
public import Solution.Catalog.Atoms5.S4N0.RA2936.Part45

/-!
# The refutation of $2936_{3013}$, part 46
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S4N0.RA2936

open Cslib.RelationAlgebra

/-- The lemmas of part 46. -/
def lemmas46 : List CycleCode.ChunkLemma :=
  [⟨2, 0o100000010, 0, 1, 2, 3, [0o00100000120], [0]⟩]

/-- The networks of the lemmas of part 46 are well formed and occur in no representation. -/
theorem dead46 : ∀ p ∈ lemmas46.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunk _
    (auts := auts)
    (prev :=
      [lemmas45.map (fun l => (l.n, l.code))])
    (refs :=
      [(0, 0)])
    (imports :=
      [(3, 0o310000030200000120)])
    (CycleCode.dead_cons dead45 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S4N0.RA2936
