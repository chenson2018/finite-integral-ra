/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S4N0.RA2630.Base
public import Solution.Catalog.Atoms5.S4N0.RA2630.Part40

/-!
# The refutation of $2630_{3013}$, part 41
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S4N0.RA2630

open Cslib.RelationAlgebra

/-- The lemmas of part 41. -/
def lemmas41 : List CycleCode.ChunkLemma :=
  [⟨6, 0o412420040212300120123002110420042240100233210, 0, 1, 4, 3, [0o00606214035], [0]⟩]

/-- The networks of the lemmas of part 41 are well formed and occur in no representation. -/
theorem dead41 : ∀ p ∈ lemmas41.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunk _
    (auts := auts)
    (prev :=
      [lemmas40.map (fun l => (l.n, l.code))])
    (refs :=
      [(0, 1)])
    (imports :=
      [(7, 0o434444040412120340212404120324042130320412230104244210)])
    (CycleCode.dead_cons dead40 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S4N0.RA2630
