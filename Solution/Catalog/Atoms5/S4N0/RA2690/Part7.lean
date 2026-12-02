/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S4N0.RA2690.Base
public import Solution.Catalog.Atoms5.S4N0.RA2690.Part3
public import Solution.Catalog.Atoms5.S4N0.RA2690.Part4
public import Solution.Catalog.Atoms5.S4N0.RA2690.Part6

/-!
# The refutation of $2690_{3013}$, part 7
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S4N0.RA2690

open Cslib.RelationAlgebra

/-- The lemmas of part 7. -/
def lemmas7 : List CycleCode.ChunkLemma :=
  [⟨4, 0o341000030410000440100001110, 0, 1, 3, 4, [0o00400043210, 0o10200012430, 0o00400042310,
    0o20300004312, 0o10200013420, 0o30100003240], [0, 1, 2, 3, 4, 5]⟩,
   ⟨4, 0o434000040430000340100004310, 0, 1, 3, 3, [0o40400041032, 0o50000010234, 0o50000001324],
    [0, 1, 2]⟩]

/-- The networks of the lemmas of part 7 are well formed and occur in no representation. -/
theorem dead7 : ∀ p ∈ lemmas7.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunk _
    (auts := auts)
    (prev :=
      [lemmas3.map (fun l => (l.n, l.code)),
       lemmas4.map (fun l => (l.n, l.code)),
       lemmas6.map (fun l => (l.n, l.code))])
    (refs :=
      [(0, 2), (2, 0), (0, 3), (1, 0), (0, 10), (2, 1)])
    (imports :=
      [(5, 0o324300030341000230410004440100031110), (5, 0o444100040231000420430004340100011310),
       (5, 0o311100030343000130430001440400013340), (4, 0o341000030410000440300001130),
       (5, 0o331100030134000310430001340400014340), (5, 0o143300010343000430410003440200033120)])
    (CycleCode.dead_cons dead3 <|
      CycleCode.dead_cons dead4 <|
      CycleCode.dead_cons dead6 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S4N0.RA2690
