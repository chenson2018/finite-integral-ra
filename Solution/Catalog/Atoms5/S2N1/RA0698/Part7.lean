/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S2N1.RA0698.Base
public import Solution.Catalog.Atoms5.S2N1.RA0698.Part6

/-!
# The refutation of $698_{1316}$, part 7
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S2N1.RA698

open Cslib.RelationAlgebra

/-- The lemmas of part 7. -/
def lemmas7 : List CycleCode.ChunkLemma :=
  [⟨4, 0o112000010310000140200002120, 0, 1, 4, 3, [0o00200031402, 0o10200021403, 0o20400041032,
    0o30200030412], [0, 1, 2, 3]⟩,
   ⟨4, 0o221000020340000240100001310, 0, 1, 4, 2, [0o40400041023, 0o50400041023], [0, 1]⟩]

/-- The networks of the lemmas of part 7 are well formed and occur in no representation. -/
theorem dead7 : ∀ p ∈ lemmas7.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunk _
    (auts := auts)
    (prev :=
      [lemmas6.map (fun l => (l.n, l.code))])
    (refs :=
      [(0, 0), (0, 1), (0, 2), (0, 3), (0, 4), (0, 5)])
    (imports :=
      [(5, 0o112100010424000130320002240100013210), (5, 0o321100040421000230320001240200011220),
       (5, 0o331400040214000420210001120100033110), (5, 0o221100020421000230340001240400011330),
       (5, 0o231100020142000410310001340200012120), (5, 0o231400020142000410310001340200032120)])
    (CycleCode.dead_cons dead6 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S2N1.RA698
