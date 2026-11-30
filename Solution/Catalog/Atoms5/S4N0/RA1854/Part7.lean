/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S4N0.RA1854.Base
public import Solution.Catalog.Atoms5.S4N0.RA1854.Part3
public import Solution.Catalog.Atoms5.S4N0.RA1854.Part6

/-!
# The refutation of $1854_{3013}$, part 7
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S4N0.RA1854

open Cslib.RelationAlgebra

/-- The lemmas of part 7. -/
def lemmas7 : List CycleCode.ChunkLemma :=
  [⟨5, 0o444400040444000440440004440200044420, 0, 1, 2, 3, [0o00200210543, 0o00200310542,
    0o00200410532, 0o10400451032], [0, 1, 2, 3]⟩]

/-- The networks of the lemmas of part 7 are well formed and occur in no representation. -/
theorem dead7 : ∀ p ∈ lemmas7.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunk _
    (auts := auts)
    (prev :=
      [lemmas3.map (fun l => (l.n, l.code)),
       lemmas6.map (fun l => (l.n, l.code))])
    (refs :=
      [(1, 5), (0, 6)])
    (imports :=
      [(6, 0o441440040234400420244001320440044440400444440),
       (6, 0o444440040324400430244004220440044440400444440)])
    (CycleCode.dead_cons dead3 <|
      CycleCode.dead_cons dead6 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S4N0.RA1854
