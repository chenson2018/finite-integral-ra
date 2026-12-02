/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S2N1.RA0758.Base
public import Solution.Catalog.Atoms5.S2N1.RA0758.Part64

/-!
# The refutation of $758_{1316}$, part 65
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S2N1.RA758

open Cslib.RelationAlgebra

/-- The lemmas of part 65. -/
def lemmas65 : List CycleCode.ChunkLemma :=
  [⟨4, 0o243000020430000330400004430, 0, 1, 2, 2, [0o00000021304, 0o00000031204], [0, 1]⟩]

/-- The networks of the lemmas of part 65 are well formed and occur in no representation. -/
theorem dead65 : ∀ p ∈ lemmas65.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunk _
    (auts := auts)
    (prev :=
      [lemmas64.map (fun l => (l.n, l.code))])
    (refs :=
      [(0, 3)])
    (imports :=
      [(5, 0o423100030342000240320004340200012220)])
    (CycleCode.dead_cons dead64 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S2N1.RA758
