/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S2N1.RA0439.Base
public import Solution.Catalog.Atoms5.S2N1.RA0439.Part1
public import Solution.Catalog.Atoms5.S2N1.RA0439.Part2

/-!
# The refutation of $439_{1316}$, part 3
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S2N1.RA439

open Cslib.RelationAlgebra

/-- The lemmas of part 3. -/
def lemmas3 : List CycleCode.ChunkLemma :=
  [⟨5, 0o333200040211000420110004110200021120, 0, 1, 3, 1, [0o00100140352, 0o00100140253,
    0o10100403251], [0, 1, 2]⟩,
   ⟨5, 0o241100020411000330330001140200011420, 0, 1, 1, 4, [0o20100321450, 0o20100421350,
    0o30100214350], [0, 1, 2]⟩]

/-- The networks of the lemmas of part 3 are well formed and occur in no representation. -/
theorem dead3 : ∀ p ∈ lemmas3.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunk _
    (auts := auts)
    (prev :=
      [lemmas1.map (fun l => (l.n, l.code)),
       lemmas2.map (fun l => (l.n, l.code))])
    (refs :=
      [(1, 0), (0, 0), (1, 1), (0, 2)])
    (imports :=
      [(6, 0o421110030233300220131001410320014440200141220),
       (6, 0o233330020113200410231004120310044440100421110),
       (6, 0o412210030333300140132002410310024440100142110),
       (6, 0o333330040113200410231004120310044440100421110)])
    (CycleCode.dead_cons dead1 <|
      CycleCode.dead_cons dead2 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S2N1.RA439
