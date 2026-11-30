/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S2N1.RA1167.Base
public import Solution.Catalog.Atoms5.S2N1.RA1167.Part4
public import Solution.Catalog.Atoms5.S2N1.RA1167.Part5
public import Solution.Catalog.Atoms5.S2N1.RA1167.Part7

/-!
# The refutation of $1167_{1316}$, part 8
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S2N1.RA1167

open Cslib.RelationAlgebra

/-- The lemmas of part 8. -/
def lemmas8 : List CycleCode.ChunkLemma :=
  [⟨4, 0o421000030210000220100001110, 0, 1, 1, 3, [0o00100003142, 0o10200003412, 0o20100003241],
    [0, 1, 2]⟩,
   ⟨4, 0o111000010340000140200001320, 0, 1, 2, 2, [0o30100021043, 0o31100020143, 0o40100021043,
    0o50400041023, 0o51400040123], [0, 1, 2, 3, 4]⟩]

/-- The networks of the lemmas of part 8 are well formed and occur in no representation. -/
theorem dead8 : ∀ p ∈ lemmas8.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunk _
    (auts := auts)
    (prev :=
      [lemmas4.map (fun l => (l.n, l.code)),
       lemmas5.map (fun l => (l.n, l.code)),
       lemmas7.map (fun l => (l.n, l.code))])
    (refs :=
      [(1, 0), (2, 0), (2, 1), (2, 3), (2, 2), (0, 3)])
    (imports :=
      [(4, 0o224000020420000230200003220), (5, 0o111100010324000140320001240200013220),
       (5, 0o111100010432000130320001440300012240), (5, 0o341100040221000320210001220400011130),
       (5, 0o342100040221000320210002220100011110), (5, 0o222400020241000220310002340100031110)])
    (CycleCode.dead_cons dead4 <|
      CycleCode.dead_cons dead5 <|
      CycleCode.dead_cons dead7 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S2N1.RA1167
