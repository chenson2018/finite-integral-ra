/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S4N0.RA2750.Base
public import Solution.Catalog.Atoms5.S4N0.RA2750.Part2

/-!
# The refutation of $2750_{3013}$, part 3
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S4N0.RA2750

open Cslib.RelationAlgebra

/-- The lemmas of part 3. -/
def lemmas3 : List CycleCode.ChunkLemma :=
  [⟨6, 0o314410030424200140124004210320044230100124210, 0, 1, 3, 3, [0o00300006035,
    0o10300006450, 0o20100001065], [0, 1, 2]⟩,
   ⟨6, 0o243140020314100430442003140240014420100412410, 0, 1, 3, 3, [0o10300006340,
    0o00000005236, 0o20100001064, 0o10300006251, 0o30000005206, 0o00300006024, 0o40100000165], [0,
    1, 2, 3, 4, 5, 5, 0, 6, 2]⟩]

/-- The networks of the lemmas of part 3 are well formed and occur in no representation. -/
theorem dead3 : ∀ p ∈ lemmas3.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunk _
    (auts := auts)
    (prev :=
      [lemmas2.map (fun l => (l.n, l.code))])
    (refs :=
      [(0, 1), (0, 5), (0, 4), (0, 3), (0, 0)])
    (imports :=
      [(4, 0o341000030410000440100001110), (4, 0o123000010320000230100003210),
       (4, 0o134000010310000330400004140), (4, 0o341000030410000440300001130),
       (4, 0o134000010310000330100004110)])
    (CycleCode.dead_cons dead2 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S4N0.RA2750
