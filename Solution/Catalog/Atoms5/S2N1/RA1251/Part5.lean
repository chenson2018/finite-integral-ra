/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S2N1.RA1251.Base
public import Solution.Catalog.Atoms5.S2N1.RA1251.Part2
public import Solution.Catalog.Atoms5.S2N1.RA1251.Part4

/-!
# The refutation of $1251_{1316}$, part 5
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S2N1.RA1251

open Cslib.RelationAlgebra

/-- The lemmas of part 5. -/
def lemmas5 : List CycleCode.ChunkLemma :=
  [⟨4, 0o122000010220000220100002210, 0, 1, 2, 3, [0o00200010432, 0o00200010423, 0o10100003241],
    [0, 1, 2]⟩]

/-- The networks of the lemmas of part 5 are well formed and occur in no representation. -/
theorem dead5 : ∀ p ∈ lemmas5.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunk _
    (auts := auts)
    (prev :=
      [lemmas2.map (fun l => (l.n, l.code)),
       lemmas4.map (fun l => (l.n, l.code))])
    (refs :=
      [(1, 0), (0, 0)])
    (imports :=
      [(5, 0o142200010222000320410002230100022110), (4, 0o132000010320000440300002240)])
    (CycleCode.dead_cons dead2 <|
      CycleCode.dead_cons dead4 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S2N1.RA1251
