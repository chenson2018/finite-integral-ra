/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S2N1.RA1054.Base
public import Solution.Catalog.Atoms5.S2N1.RA1054.Part2

/-!
# The refutation of $1054_{1316}$, part 3
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S2N1.RA1054

open Cslib.RelationAlgebra

/-- The lemmas of part 3. -/
def lemmas3 : List CycleCode.ChunkLemma :=
  [⟨5, 0o231100020144000410210001320400013130, 0, 1, 4, 2, [0o00100231054, 0o10100231054], [0,
    1]⟩,
   ⟨5, 0o241100020144000310210001320400013130, 0, 1, 4, 2, [0o20100231054, 0o30100231054], [0,
    1]⟩]

/-- The networks of the lemmas of part 3 are well formed and occur in no representation. -/
theorem dead3 : ∀ p ∈ lemmas3.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunk _
    (auts := auts)
    (prev :=
      [lemmas2.map (fun l => (l.n, l.code))])
    (refs :=
      [(0, 0), (0, 1), (0, 4), (0, 5)])
    (imports :=
      [(6, 0o121240010444200230421001330410023230400321130),
       (6, 0o121240010444200230421001330410023230300321140),
       (6, 0o121230010444200230421001330410023230400421130),
       (6, 0o121230010444200230421001330410023230300421140)])
    (CycleCode.dead_cons dead2 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S2N1.RA1054
