/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S4N0.RA1850.Base
public import Solution.Catalog.Atoms5.S4N0.RA1850.Part52

/-!
# The refutation of $1850_{3013}$, part 53
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S4N0.RA1850

open Cslib.RelationAlgebra

/-- The lemmas of part 53. -/
def lemmas53 : List CycleCode.ChunkLemma :=
  [⟨4, 0o432000040320000330100002210, 0, 1, 4, 4, [0o00200032410, 0o00200023410], [0, 1]⟩]

/-- The networks of the lemmas of part 53 are well formed and occur in no representation. -/
theorem dead53 : ∀ p ∈ lemmas53.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunk _
    (auts := auts)
    (prev :=
      [lemmas52.map (fun l => (l.n, l.code))])
    (refs :=
      [(0, 7)])
    (imports :=
      [(5, 0o443200040132000410440003340100022410)])
    (CycleCode.dead_cons dead52 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S4N0.RA1850
