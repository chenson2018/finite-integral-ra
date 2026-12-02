/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S4N0.RA2820.Base
public import Solution.Catalog.Atoms5.S4N0.RA2820.Part3
public import Solution.Catalog.Atoms5.S4N0.RA2820.Part17

/-!
# The refutation of $2820_{3013}$, part 18
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S4N0.RA2820

open Cslib.RelationAlgebra

/-- The lemmas of part 18. -/
def lemmas18 : List CycleCode.ChunkLemma :=
  [⟨5, 0o432100040243000320340002430200013420, 0, 1, 4, 4, [0o00500543012, 0o10500541230], [0,
    1]⟩]

/-- The networks of the lemmas of part 18 are well formed and occur in no representation. -/
theorem dead18 : ∀ p ∈ lemmas18.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunk _
    (auts := auts)
    (prev :=
      [lemmas3.map (fun l => (l.n, l.code)),
       lemmas17.map (fun l => (l.n, l.code))])
    (refs :=
      [(1, 7), (0, 3)])
    (imports :=
      [(6, 0o124420010412300240342004130240042420300232430),
       (6, 0o342240030234100420342002330240024420300412430)])
    (CycleCode.dead_cons dead3 <|
      CycleCode.dead_cons dead17 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S4N0.RA2820
