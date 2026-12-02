/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S4N0.RA2630.Base
public import Solution.Catalog.Atoms5.S4N0.RA2630.Part35

/-!
# The refutation of $2630_{3013}$, part 36
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S4N0.RA2630

open Cslib.RelationAlgebra

/-- The lemmas of part 36. -/
def lemmas36 : List CycleCode.ChunkLemma :=
  [⟨6, 0o412420040212400120124002110420042240100244210, 0, 1, 3, 3, [0o00606103254], [0]⟩]

/-- The networks of the lemmas of part 36 are well formed and occur in no representation. -/
theorem dead36 : ∀ p ∈ lemmas36.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunk _
    (auts := auts)
    (prev :=
      [lemmas35.map (fun l => (l.n, l.code))])
    (refs :=
      [(0, 0)])
    (imports :=
      [(7, 0o334444030124420310422404240112044210210442120404242140)])
    (CycleCode.dead_cons dead35 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S4N0.RA2630
