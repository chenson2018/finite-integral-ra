/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S2N1.RA1054.Base
public import Solution.Catalog.Atoms5.S2N1.RA1054.Part5

/-!
# The refutation of $1054_{1316}$, part 6
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S2N1.RA1054

open Cslib.RelationAlgebra

/-- The lemmas of part 6. -/
def lemmas6 : List CycleCode.ChunkLemma :=
  [⟨4, 0o424000030410000230100003110, 0, 1, 2, 3, [0o00300024130, 0o10400041230], [0, 1]⟩,
   ⟨4, 0o323000040420000230100004210, 0, 1, 1, 3, [0o20000020314, 0o11200021430, 0o30000020314],
    [0, 1, 2]⟩]

/-- The networks of the lemmas of part 6 are well formed and occur in no representation. -/
theorem dead6 : ∀ p ∈ lemmas6.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunk _
    (auts := auts)
    (prev :=
      [lemmas5.map (fun l => (l.n, l.code))])
    (refs :=
      [(0, 1), (0, 2), (0, 3), (0, 4)])
    (imports :=
      [(5, 0o443100030312000340210004120400012130), (5, 0o333200040321000440310004240400021130),
       (5, 0o244400020411000330210003120400031130), (5, 0o244400020411000330240003120400031330)])
    (CycleCode.dead_cons dead5 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S2N1.RA1054
