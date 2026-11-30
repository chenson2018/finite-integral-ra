/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S2N1.RA0439.Base
public import Solution.Catalog.Atoms5.S2N1.RA0439.Part3
public import Solution.Catalog.Atoms5.S2N1.RA0439.Part4

/-!
# The refutation of $439_{1316}$, part 5
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S2N1.RA439

open Cslib.RelationAlgebra

/-- The lemmas of part 5. -/
def lemmas5 : List CycleCode.ChunkLemma :=
  [⟨5, 0o122100010142000210410002330100012110, 0, 1, 4, 3, [0o00100321054, 0o10400053024,
    0o20200042530], [0, 1, 2]⟩,
   ⟨5, 0o114200010241000120410003330100021110, 0, 1, 2, 3, [0o10400053240], [0]⟩]

/-- The networks of the lemmas of part 5 are well formed and occur in no representation. -/
theorem dead5 : ∀ p ∈ lemmas5.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunk _
    (auts := auts)
    (prev :=
      [lemmas3.map (fun l => (l.n, l.code)),
       lemmas4.map (fun l => (l.n, l.code))])
    (refs :=
      [(1, 0), (0, 0), (0, 1)])
    (imports :=
      [(6, 0o142410010414200330142002110410033330100122110),
       (5, 0o333200040211000420110004110200021120), (5, 0o241100020411000330330001140200011420)])
    (CycleCode.dead_cons dead3 <|
      CycleCode.dead_cons dead4 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S2N1.RA439
