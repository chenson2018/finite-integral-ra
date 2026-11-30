/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S2N1.RA0731.Base
public import Solution.Catalog.Atoms5.S2N1.RA0731.Part6

/-!
# The refutation of $731_{1316}$, part 7
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S2N1.RA731

open Cslib.RelationAlgebra

/-- The lemmas of part 7. -/
def lemmas7 : List CycleCode.ChunkLemma :=
  [⟨4, 0o421000030210000220100001110, 0, 1, 1, 3, [0o00300014032, 0o10100023140, 0o20100032140],
    [0, 1, 2]⟩,
   ⟨4, 0o241000020410000330100001110, 0, 1, 1, 3, [0o30100031240, 0o40100013240], [0, 1]⟩]

/-- The networks of the lemmas of part 7 are well formed and occur in no representation. -/
theorem dead7 : ∀ p ∈ lemmas7.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunk _
    (auts := auts)
    (prev :=
      [lemmas6.map (fun l => (l.n, l.code))])
    (refs :=
      [(0, 0), (0, 1), (0, 2), (0, 3), (0, 4)])
    (imports :=
      [(5, 0o412200030122000110110002210400022130), (5, 0o322100040241000220410002330100011110),
       (5, 0o424100030241000220410003330100011110), (5, 0o423100030341000240310004340100011110),
       (5, 0o334100040241000420410003330100011110)])
    (CycleCode.dead_cons dead6 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S2N1.RA731
