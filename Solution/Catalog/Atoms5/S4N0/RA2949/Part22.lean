/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S4N0.RA2949.Base
public import Solution.Catalog.Atoms5.S4N0.RA2949.Part19
public import Solution.Catalog.Atoms5.S4N0.RA2949.Part21

/-!
# The refutation of $2949_{3013}$, part 22
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S4N0.RA2949

open Cslib.RelationAlgebra

/-- The lemmas of part 22. -/
def lemmas22 : List CycleCode.ChunkLemma :=
  [⟨4, 0o241000020210000420100001110, 0, 1, 4, 4, [0o00300004130, 0o10200001430, 0o20100031240,
    0o30100023140, 0o40200030412], [0, 1, 2, 0, 1, 3, 0, 1, 4]⟩,
   ⟨4, 0o241000020310000430100001110, 0, 1, 4, 3, [0o50200013420, 0o60200001430, 0o10200003410],
    [0, 1, 2]⟩]

/-- The networks of the lemmas of part 22 are well formed and occur in no representation. -/
theorem dead22 : ∀ p ∈ lemmas22.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunk _
    (auts := auts)
    (prev :=
      [lemmas19.map (fun l => (l.n, l.code)),
       lemmas21.map (fun l => (l.n, l.code))])
    (refs :=
      [(0, 0), (0, 1), (1, 0), (1, 1), (1, 2), (1, 3), (0, 2)])
    (imports :=
      [(4, 0o414000040410000140100004110), (4, 0o441000040340000430100001410),
       (5, 0o424100040241000220110004410400011140), (5, 0o222100020441000240410002440400011140),
       (5, 0o144200010411000440430004140200021320), (5, 0o433100040121000310240003220100011410),
       (4, 0o341000030240000420100001410)])
    (CycleCode.dead_cons dead19 <|
      CycleCode.dead_cons dead21 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S4N0.RA2949
