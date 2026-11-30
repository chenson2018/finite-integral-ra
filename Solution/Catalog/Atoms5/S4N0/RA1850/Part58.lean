/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S4N0.RA1850.Base
public import Solution.Catalog.Atoms5.S4N0.RA1850.Part56
public import Solution.Catalog.Atoms5.S4N0.RA1850.Part57

/-!
# The refutation of $1850_{3013}$, part 58
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S4N0.RA1850

open Cslib.RelationAlgebra

/-- The lemmas of part 58. -/
def lemmas58 : List CycleCode.ChunkLemma :=
  [⟨4, 0o111000010110000110200001120, 0, 1, 1, 4, [0o00100031240, 0o10300024103, 0o10300034102,
    0o20300034102], [0, 1, 2, 3]⟩,
   ⟨4, 0o121000010110000210200001120, 0, 1, 1, 4, [0o00300034012, 0o30200001430, 0o21200031420],
    [0, 1, 2, 1]⟩,
   ⟨4, 0o311000030210000120100001110, 0, 1, 4, 4, [0o40200001420, 0o41200002430, 0o50300034021],
    [0, 0, 1, 2]⟩]

/-- The networks of the lemmas of part 58 are well formed and occur in no representation. -/
theorem dead58 : ∀ p ∈ lemmas58.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunk _
    (auts := auts)
    (prev :=
      [lemmas56.map (fun l => (l.n, l.code)),
       lemmas57.map (fun l => (l.n, l.code))])
    (refs :=
      [(1, 0), (1, 1), (1, 2), (0, 0), (0, 1), (1, 3)])
    (imports :=
      [(5, 0o112100010142000110210002420100012110), (5, 0o211100020413000140210001120100013110),
       (5, 0o311100030413000140210001120100013110), (4, 0o422000040210000220100002110),
       (4, 0o421000040240000220100001410), (5, 0o413100040444000140110003410200014120)])
    (CycleCode.dead_cons dead56 <|
      CycleCode.dead_cons dead57 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S4N0.RA1850
