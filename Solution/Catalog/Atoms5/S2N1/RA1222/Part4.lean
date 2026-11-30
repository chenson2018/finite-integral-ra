/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S2N1.RA1222.Base
public import Solution.Catalog.Atoms5.S2N1.RA1222.Part3

/-!
# The refutation of $1222_{1316}$, part 4
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S2N1.RA1222

open Cslib.RelationAlgebra

/-- The lemmas of part 4. -/
def lemmas4 : List CycleCode.ChunkLemma :=
  [⟨4, 0o141000010410000330300001140, 0, 1, 2, 1, [0o00100031240, 0o10100021043, 0o10100031042],
    [0, 1, 2]⟩]

/-- The networks of the lemmas of part 4 are well formed and occur in no representation. -/
theorem dead4 : ∀ p ∈ lemmas4.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunk _
    (auts := auts)
    (prev :=
      [lemmas3.map (fun l => (l.n, l.code))])
    (refs :=
      [(0, 2), (0, 3)])
    (imports :=
      [(5, 0o412100030313000140210002120200014120), (5, 0o412100030313000140210002120400014130)])
    (CycleCode.dead_cons dead3 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S2N1.RA1222
