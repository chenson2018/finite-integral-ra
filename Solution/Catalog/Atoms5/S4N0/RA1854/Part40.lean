/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S4N0.RA1854.Base
public import Solution.Catalog.Atoms5.S4N0.RA1854.Part39

/-!
# The refutation of $1854_{3013}$, part 40
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S4N0.RA1854

open Cslib.RelationAlgebra

/-- The lemmas of part 40. -/
def lemmas40 : List CycleCode.ChunkLemma :=
  [⟨1, 0o0, 0, 0, 1, 1, [0o00100000010], [0]⟩]

/-- The networks of the lemmas of part 40 are well formed and occur in no representation. -/
theorem dead40 : ∀ p ∈ lemmas40.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunk _
    (auts := auts)
    (prev :=
      [lemmas39.map (fun l => (l.n, l.code))])
    (refs :=
      [(0, 0)])
    (imports :=
      [(2, 0o100000010)])
    (CycleCode.dead_cons dead39 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S4N0.RA1854
