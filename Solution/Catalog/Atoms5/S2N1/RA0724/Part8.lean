/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S2N1.RA0724.Base
public import Solution.Catalog.Atoms5.S2N1.RA0724.Part7

/-!
# The refutation of $724_{1316}$, part 8
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S2N1.RA724

open Cslib.RelationAlgebra

/-- The lemmas of part 8. -/
def lemmas8 : List CycleCode.ChunkLemma :=
  [⟨3, 0o110000010100000110, 0, 1, 1, 3, [0o00200001320, 0o10100001230], [0, 1]⟩]

/-- The networks of the lemmas of part 8 are well formed and occur in no representation. -/
theorem dead8 : ∀ p ∈ lemmas8.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunk _
    (auts := auts)
    (prev :=
      [lemmas7.map (fun l => (l.n, l.code))])
    (refs :=
      [(0, 0), (0, 1)])
    (imports :=
      [(4, 0o411000030110000110100001110), (4, 0o141000010310000340100001110)])
    (CycleCode.dead_cons dead7 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S2N1.RA724
