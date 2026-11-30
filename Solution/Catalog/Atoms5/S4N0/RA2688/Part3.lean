/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S4N0.RA2688.Base
public import Solution.Catalog.Atoms5.S4N0.RA2688.Part1
public import Solution.Catalog.Atoms5.S4N0.RA2688.Part2

/-!
# The refutation of $2688_{3013}$, part 3
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S4N0.RA2688

open Cslib.RelationAlgebra

/-- The lemmas of part 3. -/
def lemmas3 : List CycleCode.ChunkLemma :=
  [⟨6, 0o114240010414200140243004120340024430400423440, 0, 1, 4, 4, [0o00400060432,
    0o00400061523, 0o10300006524], [0, 0, 1, 2]⟩,
   ⟨6, 0o424210040143100210324004430420023240400114240, 0, 1, 4, 4, [0o00300016453], [0]⟩,
   ⟨6, 0o432240040214300320441002140230024420100431310, 0, 1, 3, 3, [0o10000000456,
    0o20000031546, 0o00200013652], [0, 1, 2]⟩]

/-- The networks of the lemmas of part 3 are well formed and occur in no representation. -/
theorem dead3 : ∀ p ∈ lemmas3.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunk _
    (auts := auts)
    (prev :=
      [lemmas1.map (fun l => (l.n, l.code)),
       lemmas2.map (fun l => (l.n, l.code))])
    (refs :=
      [(0, 2), (1, 0), (0, 3)])
    (imports :=
      [(5, 0o432200040234000320410002340200024120), (4, 0o343000030410000440100003110),
       (5, 0o432200040243000320410002440200023120)])
    (CycleCode.dead_cons dead1 <|
      CycleCode.dead_cons dead2 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S4N0.RA2688
