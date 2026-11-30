/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S4N0.RA2955.Base
public import Solution.Catalog.Atoms5.S4N0.RA2955.Part7
public import Solution.Catalog.Atoms5.S4N0.RA2955.Part9

/-!
# The refutation of $2955_{3013}$, part 10
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S4N0.RA2955

open Cslib.RelationAlgebra

/-- The lemmas of part 10. -/
def lemmas10 : List CycleCode.ChunkLemma :=
  [⟨4, 0o421000040210000220100001110, 0, 1, 1, 4, [0o00200032410, 0o10200032410, 0o10200023410],
    [0, 1, 2]⟩,
   ⟨4, 0o431000040210000320100001110, 0, 1, 1, 4, [0o10300014320, 0o20300004321, 0o30300004230],
    [0, 1, 2]⟩]

/-- The networks of the lemmas of part 10 are well formed and occur in no representation. -/
theorem dead10 : ∀ p ∈ lemmas10.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunk _
    (auts := auts)
    (prev :=
      [lemmas7.map (fun l => (l.n, l.code)),
       lemmas9.map (fun l => (l.n, l.code))])
    (refs :=
      [(1, 0), (1, 1), (1, 2), (0, 0)])
    (imports :=
      [(5, 0o422100040221000220410002240100011110), (5, 0o432100040221000320410002240100011110),
       (5, 0o111100010234000120430001340200014320), (4, 0o341000030410000440100001110)])
    (CycleCode.dead_cons dead7 <|
      CycleCode.dead_cons dead9 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S4N0.RA2955
