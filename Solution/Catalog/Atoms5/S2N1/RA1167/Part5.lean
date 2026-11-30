/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S2N1.RA1167.Base
public import Solution.Catalog.Atoms5.S2N1.RA1167.Part1
public import Solution.Catalog.Atoms5.S2N1.RA1167.Part2
public import Solution.Catalog.Atoms5.S2N1.RA1167.Part4

/-!
# The refutation of $1167_{1316}$, part 5
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S2N1.RA1167

open Cslib.RelationAlgebra

/-- The lemmas of part 5. -/
def lemmas5 : List CycleCode.ChunkLemma :=
  [⟨4, 0o224000020420000230200003220, 0, 1, 2, 2, [0o00200021430, 0o10100023140, 0o10100032041],
    [0, 1, 2]⟩,
   ⟨4, 0o222000020220000220400002230, 0, 1, 2, 4, [0o20300004320, 0o30100031240, 0o30100021340],
    [0, 1, 2]⟩]

/-- The networks of the lemmas of part 5 are well formed and occur in no representation. -/
theorem dead5 : ∀ p ∈ lemmas5.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunk _
    (auts := auts)
    (prev :=
      [lemmas1.map (fun l => (l.n, l.code)),
       lemmas2.map (fun l => (l.n, l.code)),
       lemmas4.map (fun l => (l.n, l.code))])
    (refs :=
      [(2, 0), (0, 0), (1, 0), (2, 1)])
    (imports :=
      [(5, 0o422200030222000220220002220400022230), (5, 0o242200020234000320220002420200023220),
       (4, 0o222000020220000220200002220), (5, 0o224200020234000220220003420200023220)])
    (CycleCode.dead_cons dead1 <|
      CycleCode.dead_cons dead2 <|
      CycleCode.dead_cons dead4 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S2N1.RA1167
