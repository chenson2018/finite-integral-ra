/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S2N1.RA0738.Base
public import Solution.Catalog.Atoms5.S2N1.RA0738.Part27

/-!
# The refutation of $738_{1316}$, part 28
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S2N1.RA738

open Cslib.RelationAlgebra

/-- The lemmas of part 28. -/
def lemmas28 : List CycleCode.ChunkLemma :=
  [⟨3, 0o110000010200000120, 0, 1, 4, 3, [0o00100002130, 0o10100001230, 0o20100001032], [0, 1,
    2]⟩]

/-- The networks of the lemmas of part 28 are well formed and occur in no representation. -/
theorem dead28 : ∀ p ∈ lemmas28.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunk _
    (auts := auts)
    (prev :=
      [lemmas27.map (fun l => (l.n, l.code))])
    (refs :=
      [(0, 0), (0, 1), (0, 2)])
    (imports :=
      [(4, 0o111000010420000130300001240), (4, 0o142000010210000320300002140),
       (4, 0o241000020410000330400001130)])
    (CycleCode.dead_cons dead27 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S2N1.RA738
