/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S2N1.RA1224.Base
public import Solution.Catalog.Atoms5.S2N1.RA1224.Part0
public import Solution.Catalog.Atoms5.S2N1.RA1224.Part1

/-!
# The refutation of $1224_{1316}$, part 2
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S2N1.RA1224

open Cslib.RelationAlgebra

/-- The lemmas of part 2. -/
def lemmas2 : List CycleCode.ChunkLemma :=
  [⟨5, 0o112100010124000110410002230300013140, 0, 1, 1, 1, [0o00000304215, 0o10500530412], [0,
    1]⟩]

/-- The networks of the lemmas of part 2 are well formed and occur in no representation. -/
theorem dead2 : ∀ p ∈ lemmas2.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunk _
    (auts := auts)
    (prev :=
      [lemmas0.map (fun l => (l.n, l.code)),
       lemmas1.map (fun l => (l.n, l.code))])
    (refs :=
      [(0, 2), (1, 1)])
    (imports :=
      [(6, 0o411230030114100110124001110410023230100413110),
       (6, 0o213140020412100130141004110210012320300311140)])
    (CycleCode.dead_cons dead0 <|
      CycleCode.dead_cons dead1 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S2N1.RA1224
