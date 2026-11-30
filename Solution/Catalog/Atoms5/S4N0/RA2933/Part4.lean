/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S4N0.RA2933.Base
public import Solution.Catalog.Atoms5.S4N0.RA2933.Part3

/-!
# The refutation of $2933_{3013}$, part 4
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S4N0.RA2933

open Cslib.RelationAlgebra

/-- The lemmas of part 4. -/
def lemmas4 : List CycleCode.ChunkLemma :=
  [⟨4, 0o414000040410000140300004130, 0, 1, 4, 4, [0o00000031204, 0o10200012430, 0o20000032014,
    0o10200003421, 0o30100003142, 0o20000023104, 0o30100012043, 0o40100031042], [0, 1, 2, 3, 4, 5,
    6, 7]⟩,
   ⟨4, 0o144000010440000440100004410, 0, 1, 3, 4, [0o20200012403, 0o20200013402, 0o50400043210],
    [0, 1, 2]⟩]

/-- The networks of the lemmas of part 4 are well formed and occur in no representation. -/
theorem dead4 : ∀ p ∈ lemmas4.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunk _
    (auts := auts)
    (prev :=
      [lemmas3.map (fun l => (l.n, l.code))])
    (refs :=
      [(0, 0), (0, 1), (0, 2), (0, 3), (0, 4), (0, 7)])
    (imports :=
      [(5, 0o144100010434000440110004310400014140), (5, 0o441300040141000410340001430400031440),
       (5, 0o441400040141000410340001430400041440), (5, 0o434100040144000310440004440300014430),
       (5, 0o144400010344000430410004440400044140), (5, 0o444300040144000410440004440100034410)])
    (CycleCode.dead_cons dead3 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S4N0.RA2933
