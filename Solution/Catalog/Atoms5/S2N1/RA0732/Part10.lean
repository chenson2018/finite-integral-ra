/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S2N1.RA0732.Base
public import Solution.Catalog.Atoms5.S2N1.RA0732.Part9

/-!
# The refutation of $732_{1316}$, part 10
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S2N1.RA732

open Cslib.RelationAlgebra

/-- The lemmas of part 10. -/
def lemmas10 : List CycleCode.ChunkLemma :=
  [⟨4, 0o223000020410000230200004120, 0, 1, 4, 3, [0o00400040213, 0o10200013402, 0o20400040213,
    0o30400040213], [0, 1, 2, 3]⟩]

/-- The networks of the lemmas of part 10 are well formed and occur in no representation. -/
theorem dead10 : ∀ p ∈ lemmas10.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunk _
    (auts := auts)
    (prev :=
      [lemmas9.map (fun l => (l.n, l.code))])
    (refs :=
      [(0, 0), (0, 1), (0, 2), (0, 3)])
    (imports :=
      [(5, 0o313100040124000110420004230200013220), (5, 0o242300020432000330310002440100042110),
       (5, 0o343100040124000310420004230200013220), (5, 0o343200040124000310420004230200023220)])
    (CycleCode.dead_cons dead9 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S2N1.RA732
