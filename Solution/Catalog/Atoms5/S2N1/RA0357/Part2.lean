/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S2N1.RA0357.Base
public import Solution.Catalog.Atoms5.S2N1.RA0357.Part1

/-!
# The refutation of $357_{1316}$, part 2
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S2N1.RA357

open Cslib.RelationAlgebra

/-- The lemmas of part 2. -/
def lemmas2 : List CycleCode.ChunkLemma :=
  [⟨4, 0o211000020110000110200001120, 0, 1, 1, 2, [0o00300014320, 0o10300014230, 0o10300014320,
    0o20400043012], [0, 1, 2, 3]⟩,
   ⟨4, 0o124000010210000220100003110, 0, 1, 2, 1, [0o10200013402, 0o20300034210, 0o30000020134],
    [0, 1, 2]⟩,
   ⟨4, 0o231000020210000420200001120, 0, 1, 2, 1, [0o10000001234, 0o30400043012, 0o40400043012],
    [0, 1, 2]⟩,
   ⟨4, 0o142000010410000330100002110, 0, 1, 4, 3, [0o50400041032, 0o60000003214], [0, 1]⟩]

/-- The networks of the lemmas of part 2 are well formed and occur in no representation. -/
theorem dead2 : ∀ p ∈ lemmas2.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunk _
    (auts := auts)
    (prev :=
      [lemmas1.map (fun l => (l.n, l.code))])
    (refs :=
      [(0, 0), (0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (0, 6)])
    (imports :=
      [(5, 0o211200020221000120210001220100021110), (5, 0o211200020241000120210001320100021110),
       (5, 0o412400030112000110210002120100032110), (5, 0o121200010132000210210001420200022120),
       (5, 0o421200030132000210210001420200022120), (5, 0o332100040133000410210002420100014110),
       (5, 0o211400020141000110440001330400031330)])
    (CycleCode.dead_cons dead1 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S2N1.RA357
