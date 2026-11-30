/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S0N2.RA0040.Base
public import Solution.Catalog.Atoms5.S0N2.RA0040.Part0
public import Solution.Catalog.Atoms5.S0N2.RA0040.Part10

/-!
# The refutation of $40_{83}$, part 11
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S0N2.RA40

open Cslib.RelationAlgebra

/-- The lemmas of part 11. -/
def lemmas11 : List CycleCode.ChunkLemma :=
  [⟨6, 0o311110040112100220231002210210021410400222230, 0, 1, 1, 1, [0o00100023461,
    0o10100000265, 0o10100000264, 0o21000003016, 0o11100001462], [0, 0, 1, 2, 2, 1, 3, 3, 4, 4]⟩,
   ⟨6, 0o232330010412100430444001230410041330400423230, 0, 1, 1, 4, [0o21100001460,
    0o10100000264, 0o11000004016], [0, 0, 0, 1, 1, 2, 2, 2, 0, 0, 0, 1, 1, 0, 0, 2, 2, 0, 0]⟩,
   ⟨6, 0o413340030223300210143004120310044340400344230, 0, 1, 1, 1, [0o10300006213,
    0o20200001632, 0o10300006052, 0o10300006413, 0o21000002016], [0, 0, 0, 0, 0, 0, 1, 2, 1, 2, 3,
    3, 4, 4, 4, 4, 4]⟩,
   ⟨6, 0o442340030412100330444001230410041330400323230, 0, 1, 1, 4, [0o21100001460,
    0o10100000264, 0o11000004016], [0, 0, 1, 1, 2, 2, 2, 2, 0, 0, 1, 1, 1, 1, 0, 2, 2, 2, 0]⟩]

/-- The networks of the lemmas of part 11 are well formed and occur in no representation. -/
theorem dead11 : ∀ p ∈ lemmas11.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunk _
    (auts := auts)
    (prev :=
      [lemmas0.map (fun l => (l.n, l.code)),
       lemmas10.map (fun l => (l.n, l.code))])
    (refs :=
      [(0, 4), (1, 0), (1, 1)])
    (imports :=
      [(6, 0o222130010123200120213001110320024240100414120), (4, 0o212000010320000240300001140),
       (4, 0o234000010320000440100003120)])
    (CycleCode.dead_cons dead0 <|
      CycleCode.dead_cons dead10 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S0N2.RA40
