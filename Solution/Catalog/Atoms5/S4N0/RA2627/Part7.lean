/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S4N0.RA2627.Base
public import Solution.Catalog.Atoms5.S4N0.RA2627.Part4
public import Solution.Catalog.Atoms5.S4N0.RA2627.Part6

/-!
# The refutation of $2627_{3013}$, part 7
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S4N0.RA2627

open Cslib.RelationAlgebra

/-- The lemmas of part 7. -/
def lemmas7 : List CycleCode.ChunkLemma :=
  [⟨4, 0o311000030110000110100001110, 0, 1, 2, 4, [0o00100032140, 0o10100032041], [0, 1]⟩,
   ⟨4, 0o331000030110000310100001110, 0, 1, 4, 2, [0o20300024130, 0o30100032140], [0, 1]⟩,
   ⟨4, 0o433000040110000310100003110, 0, 1, 2, 4, [0o40100013240, 0o50100031240, 0o60100023140],
    [0, 1, 2]⟩,
   ⟨4, 0o343000030430000440100003310, 0, 1, 2, 1, [0o70200032401, 0o100100003241], [0, 1]⟩,
   ⟨4, 0o143000010430000440100003310, 0, 1, 2, 3, [0o110000031204, 0o100300004132], [0, 1]⟩,
   ⟨4, 0o144000010430000440100004310, 0, 1, 2, 3, [0o120000031204, 0o100300004132], [0, 1]⟩]

/-- The networks of the lemmas of part 7 are well formed and occur in no representation. -/
theorem dead7 : ∀ p ∈ lemmas7.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunk _
    (auts := auts)
    (prev :=
      [lemmas4.map (fun l => (l.n, l.code)),
       lemmas6.map (fun l => (l.n, l.code))])
    (refs :=
      [(1, 0), (1, 1), (1, 2), (1, 3), (1, 4), (1, 5), (1, 6), (1, 7), (0, 1), (1, 8), (1, 9)])
    (imports :=
      [(5, 0o313100030131000110410003340200011120), (5, 0o314100030141000110210004420400011140),
       (5, 0o313100030234000120310003330100014110), (5, 0o334100030141000310210004420400011140),
       (5, 0o314100030413000140310004130200013120), (5, 0o344300030141000410310004430200031120),
       (5, 0o414100040313000130410004140200013120), (5, 0o333400030334000330210003320100044110),
       (4, 0o344000030440000440100004410), (5, 0o413100040413000140310003130200013120),
       (5, 0o414100040413000140310004130200013120)])
    (CycleCode.dead_cons dead4 <|
      CycleCode.dead_cons dead6 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S4N0.RA2627
