/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S2N1.RA1046.Base
public import Solution.Catalog.Atoms5.S2N1.RA1046.Part9

/-!
# The refutation of $1046_{1316}$, part 10
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S2N1.RA1046

open Cslib.RelationAlgebra

/-- The lemmas of part 10. -/
def lemmas10 : List CycleCode.ChunkLemma :=
  [⟨3, 0o110000010100000110, 0, 1, 1, 3, [0o00100002130, 0o10100001230, 0o20100001230], [0, 1,
    2]⟩]

/-- The networks of the lemmas of part 10 are well formed and occur in no representation. -/
theorem dead10 : ∀ p ∈ lemmas10.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunk _
    (auts := auts)
    (prev :=
      [lemmas9.map (fun l => (l.n, l.code))])
    (refs :=
      [(0, 0), (0, 1), (0, 2)])
    (imports :=
      [(4, 0o111000010410000130100001110), (4, 0o141000010210000320100001110),
       (4, 0o141000010310000340100001110)])
    (CycleCode.dead_cons dead9 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S2N1.RA1046
