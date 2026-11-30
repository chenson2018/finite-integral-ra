/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S4N0.RA1801.Base
public import Solution.Catalog.Atoms5.S4N0.RA1801.Part1

/-!
# The refutation of $1801_{3013}$, part 2
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S4N0.RA1801

open Cslib.RelationAlgebra

/-- The lemmas of part 2. -/
def lemmas2 : List CycleCode.ChunkLemma :=
  [⟨4, 0o432000040320000330200002220, 0, 1, 4, 4, [0o00400043012, 0o00400042013], [0, 1]⟩,
   ⟨4, 0o323000030320000230200003220, 0, 1, 1, 2, [0o10100032140, 0o20200021430], [0, 1]⟩]

/-- The networks of the lemmas of part 2 are well formed and occur in no representation. -/
theorem dead2 : ∀ p ∈ lemmas2.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunk _
    (auts := auts)
    (prev :=
      [lemmas1.map (fun l => (l.n, l.code))])
    (refs :=
      [(0, 0), (0, 1), (0, 2)])
    (imports :=
      [(5, 0o444100040234000420220004320300014230), (5, 0o323300030322000230220003220100032210),
       (5, 0o333200030222000320410003240300022130)])
    (CycleCode.dead_cons dead1 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S4N0.RA1801
