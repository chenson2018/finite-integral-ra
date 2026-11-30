/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S2N1.RA0357.Base
public import Solution.Catalog.Atoms5.S2N1.RA0357.Part2
public import Solution.Catalog.Atoms5.S2N1.RA0357.Part4

/-!
# The refutation of $357_{1316}$, part 5
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S2N1.RA357

open Cslib.RelationAlgebra

/-- The lemmas of part 5. -/
def lemmas5 : List CycleCode.ChunkLemma :=
  [⟨4, 0o421000030210000220100001110, 0, 1, 2, 1, [0o00100002140, 0o10300034210], [0, 0, 1]⟩,
   ⟨4, 0o431000030210000420100001110, 0, 1, 2, 1, [0o00100002140, 0o20300004130], [0, 0, 1]⟩]

/-- The networks of the lemmas of part 5 are well formed and occur in no representation. -/
theorem dead5 : ∀ p ∈ lemmas5.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunk _
    (auts := auts)
    (prev :=
      [lemmas2.map (fun l => (l.n, l.code)),
       lemmas4.map (fun l => (l.n, l.code))])
    (refs :=
      [(0, 0), (1, 0), (0, 3)])
    (imports :=
      [(4, 0o211000020110000110200001120), (5, 0o242100020212000320210002120100012110),
       (4, 0o142000010410000330100002110)])
    (CycleCode.dead_cons dead2 <|
      CycleCode.dead_cons dead4 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S2N1.RA357
