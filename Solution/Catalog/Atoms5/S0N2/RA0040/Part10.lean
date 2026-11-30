/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S0N2.RA0040.Base
public import Solution.Catalog.Atoms5.S0N2.RA0040.Part1
public import Solution.Catalog.Atoms5.S0N2.RA0040.Part9

/-!
# The refutation of $40_{83}$, part 10
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S0N2.RA40

open Cslib.RelationAlgebra

/-- The lemmas of part 10. -/
def lemmas10 : List CycleCode.ChunkLemma :=
  [⟨4, 0o212000010320000240300001140, 0, 1, 4, 2, [0o00000013204, 0o10100021340, 0o20100001243],
    [0, 1, 2]⟩,
   ⟨4, 0o234000010320000440100003120, 0, 1, 2, 2, [0o30400040213, 0o40200002431, 0o20200012430,
    0o10400042031], [0, 1, 2, 3]⟩]

/-- The networks of the lemmas of part 10 are well formed and occur in no representation. -/
theorem dead10 : ∀ p ∈ lemmas10.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunk _
    (auts := auts)
    (prev :=
      [lemmas1.map (fun l => (l.n, l.code)),
       lemmas9.map (fun l => (l.n, l.code))])
    (refs :=
      [(1, 0), (1, 1), (1, 2), (0, 0), (1, 3)])
    (imports :=
      [(5, 0o243100010221000310210004110400022230), (5, 0o311200040213000210320002240300014140),
       (5, 0o414100030412000230210003210400021230), (5, 0o112100020123000220310001140400024230),
       (5, 0o123200020213000110320004240300014140)])
    (CycleCode.dead_cons dead1 <|
      CycleCode.dead_cons dead9 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S0N2.RA40
