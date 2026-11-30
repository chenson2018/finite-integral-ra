/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S2N1.RA0356.Base
public import Solution.Catalog.Atoms5.S2N1.RA0356.Part1

/-!
# The refutation of $356_{1316}$, part 2
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S2N1.RA356

open Cslib.RelationAlgebra

/-- The lemmas of part 2. -/
def lemmas2 : List CycleCode.ChunkLemma :=
  [⟨4, 0o431000030240000420300001340, 0, 1, 3, 1, [0o00400041203, 0o10000032104, 0o20200012403,
    0o30200032410, 0o40300034102], [0, 1, 2, 3, 4]⟩]

/-- The networks of the lemmas of part 2 are well formed and occur in no representation. -/
theorem dead2 : ∀ p ∈ lemmas2.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunk _
    (auts := auts)
    (prev :=
      [lemmas1.map (fun l => (l.n, l.code))])
    (refs :=
      [(0, 2), (0, 4), (0, 3), (0, 5), (0, 6)])
    (imports :=
      [(5, 0o114100010234000120430003430100013410), (5, 0o431300030241000420310001340300041140),
       (5, 0o213400020143000110430004330100034410), (5, 0o413100030424000130140004210300013340),
       (5, 0o431400030143000410320001340300034240)])
    (CycleCode.dead_cons dead1 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S2N1.RA356
