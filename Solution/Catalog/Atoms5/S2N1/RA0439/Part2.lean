/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S2N1.RA0439.Base
public import Solution.Catalog.Atoms5.S2N1.RA0439.Part0
public import Solution.Catalog.Atoms5.S2N1.RA0439.Part1

/-!
# The refutation of $439_{1316}$, part 2
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S2N1.RA439

open Cslib.RelationAlgebra

/-- The lemmas of part 2. -/
def lemmas2 : List CycleCode.ChunkLemma :=
  [⟨6, 0o421110030233300220131001410320014440200141220, 0, 1, 3, 4, [0o00100432065,
    0o10000320546, 0o20500652043], [0, 1, 2]⟩,
   ⟨6, 0o412210030333300140132002410310024440100142110, 0, 1, 3, 4, [0o30100423065,
    0o21100423065, 0o40000352046], [0, 1, 2]⟩]

/-- The networks of the lemmas of part 2 are well formed and occur in no representation. -/
theorem dead2 : ∀ p ∈ lemmas2.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunk _
    (auts := auts)
    (prev :=
      [lemmas0.map (fun l => (l.n, l.code)),
       lemmas1.map (fun l => (l.n, l.code))])
    (refs :=
      [(1, 0), (0, 0), (1, 1), (1, 2), (0, 1)])
    (imports :=
      [(6, 0o233330020113200410231004120310044440100421110),
       (6, 0o112230010214300120143002110420023330300444240),
       (6, 0o444440030114200310241003120410033330200321120),
       (6, 0o333330040113200410231004120310044440100421110),
       (6, 0o112430010214300120143002110430033330300444440)])
    (CycleCode.dead_cons dead0 <|
      CycleCode.dead_cons dead1 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S2N1.RA439
