/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S2N1.RA1165.Base
public import Solution.Catalog.Atoms5.S2N1.RA1165.Part6

/-!
# The refutation of $1165_{1316}$, part 7
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S2N1.RA1165

open Cslib.RelationAlgebra

/-- The lemmas of part 7. -/
def lemmas7 : List CycleCode.ChunkLemma :=
  [⟨4, 0o421000030210000220100001110, 0, 1, 1, 3, [0o00200001432, 0o10200001432, 0o20300034210],
    [0, 1, 2]⟩,
   ⟨4, 0o341000040210000320100001110, 0, 1, 1, 3, [0o10000002314, 0o20200013420, 0o30400043210],
    [0, 1, 2]⟩]

/-- The networks of the lemmas of part 7 are well formed and occur in no representation. -/
theorem dead7 : ∀ p ∈ lemmas7.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunk _
    (auts := auts)
    (prev :=
      [lemmas6.map (fun l => (l.n, l.code))])
    (refs :=
      [(0, 0), (0, 1), (0, 2), (0, 3)])
    (imports :=
      [(5, 0o111100010422000130220001220400012230), (5, 0o111100010422000130420001230400012230),
       (5, 0o342100040431000330210002420100011110), (5, 0o243100020341000340210004320100011110)])
    (CycleCode.dead_cons dead6 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S2N1.RA1165
