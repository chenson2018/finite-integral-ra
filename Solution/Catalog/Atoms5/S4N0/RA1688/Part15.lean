/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S4N0.RA1688.Base
public import Solution.Catalog.Atoms5.S4N0.RA1688.Part2
public import Solution.Catalog.Atoms5.S4N0.RA1688.Part14

/-!
# The refutation of $1688_{3013}$, part 15
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S4N0.RA1688

open Cslib.RelationAlgebra

/-- The lemmas of part 15. -/
def lemmas15 : List CycleCode.ChunkLemma :=
  [⟨3, 0o320000030200000220, 0, 1, 4, 2, [0o00000001023, 0o10200002310], [0, 1]⟩]

/-- The networks of the lemmas of part 15 are well formed and occur in no representation. -/
theorem dead15 : ∀ p ∈ lemmas15.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunk _
    (auts := auts)
    (prev :=
      [lemmas2.map (fun l => (l.n, l.code)),
       lemmas14.map (fun l => (l.n, l.code))])
    (refs :=
      [(1, 0), (0, 0)])
    (imports :=
      [(4, 0o232000020240000320100002410), (4, 0o232000020240000320200002420)])
    (CycleCode.dead_cons dead2 <|
      CycleCode.dead_cons dead14 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S4N0.RA1688
