/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S4N0.RA2820.Base
public import Solution.Catalog.Atoms5.S4N0.RA2820.Part3
public import Solution.Catalog.Atoms5.S4N0.RA2820.Part52

/-!
# The refutation of $2820_{3013}$, part 53
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S4N0.RA2820

open Cslib.RelationAlgebra

/-- The lemmas of part 53. -/
def lemmas53 : List CycleCode.ChunkLemma :=
  [⟨5, 0o324200030123000210310004230400023140, 0, 1, 4, 4, [0o00200310542, 0o10400053241], [0,
    1]⟩]

/-- The networks of the lemmas of part 53 are well formed and occur in no representation. -/
theorem dead53 : ∀ p ∈ lemmas53.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunk _
    (auts := auts)
    (prev :=
      [lemmas3.map (fun l => (l.n, l.code)),
       lemmas52.map (fun l => (l.n, l.code))])
    (refs :=
      [(1, 0), (0, 1)])
    (imports :=
      [(6, 0o234310020444300340421004440410034240200131120),
       (6, 0o431240040123400310132001210230023320400442340)])
    (CycleCode.dead_cons dead3 <|
      CycleCode.dead_cons dead52 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S4N0.RA2820
