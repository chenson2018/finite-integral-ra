/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S2N1.RA1054.Base
public import Solution.Catalog.Atoms5.S2N1.RA1054.Part9

/-!
# The refutation of $1054_{1316}$, part 10
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S2N1.RA1054

open Cslib.RelationAlgebra

/-- The lemmas of part 10. -/
def lemmas10 : List CycleCode.ChunkLemma :=
  [⟨3, 0o110000010100000110, 0, 1, 2, 3, [0o00200001320, 0o10200002310], [0, 1]⟩]

/-- The networks of the lemmas of part 10 are well formed and occur in no representation. -/
theorem dead10 : ∀ p ∈ lemmas10.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunk _
    (auts := auts)
    (prev :=
      [lemmas9.map (fun l => (l.n, l.code))])
    (refs :=
      [(0, 0), (0, 1)])
    (imports :=
      [(4, 0o411000030420000130100001210), (4, 0o411000030320000140100001210)])
    (CycleCode.dead_cons dead9 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S2N1.RA1054
