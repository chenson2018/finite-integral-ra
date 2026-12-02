/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S2N1.RA0584.Base
public import Solution.Catalog.Atoms5.S2N1.RA0584.Part77

/-!
# The refutation of $584_{1316}$, part 78
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S2N1.RA584

open Cslib.RelationAlgebra

/-- The lemmas of part 78. -/
def lemmas78 : List CycleCode.ChunkLemma :=
  [⟨4, 0o121000010210000220200001120, 0, 1, 2, 2, [0o00400041320, 0o10100012043, 0o11100012043,
    0o10100013042, 0o20100031042, 0o30100013042, 0o11100013042, 0o30100012043, 0o21100031042], [0,
    1, 2, 3, 4, 5, 6, 7, 8]⟩,
   ⟨4, 0o121000010210000220400001130, 0, 1, 3, 3, [0o40200031402, 0o50100010342, 0o50100010243,
    0o60300034012], [0, 1, 2, 3]⟩]

/-- The networks of the lemmas of part 78 are well formed and occur in no representation. -/
theorem dead78 : ∀ p ∈ lemmas78.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunk _
    (auts := auts)
    (prev :=
      [lemmas77.map (fun l => (l.n, l.code))])
    (refs :=
      [(0, 0), (0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (0, 6)])
    (imports :=
      [(5, 0o222200020222000220110002210100022110), (5, 0o222200020121000210210002220400021130),
       (5, 0o213100020222000120210004220400012130), (5, 0o222200020141000210210002320400021130),
       (5, 0o221100020442000230420001330100012210), (5, 0o424200030131000210410003430200021120),
       (5, 0o412100030433000130310002440200014120)])
    (CycleCode.dead_cons dead77 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S2N1.RA584
