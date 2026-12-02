/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S4N0.RA2690.Base
public import Solution.Catalog.Atoms5.S4N0.RA2690.Part3
public import Solution.Catalog.Atoms5.S4N0.RA2690.Part4
public import Solution.Catalog.Atoms5.S4N0.RA2690.Part5

/-!
# The refutation of $2690_{3013}$, part 6
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S4N0.RA2690

open Cslib.RelationAlgebra

/-- The lemmas of part 6. -/
def lemmas6 : List CycleCode.ChunkLemma :=
  [⟨5, 0o444100040231000420430004340100011310, 0, 1, 3, 3, [0o00400051340, 0o10000012345,
    0o20400054310, 0o30100032451, 0o40500534021, 0o50400051340], [0, 1, 2, 3, 4, 5]⟩,
   ⟨5, 0o143300010343000430410003440200033120, 0, 1, 4, 4, [0o60100321054, 0o70400052314,
    0o100300005241], [0, 1, 2]⟩]

/-- The networks of the lemmas of part 6 are well formed and occur in no representation. -/
theorem dead6 : ∀ p ∈ lemmas6.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunk _
    (auts := auts)
    (prev :=
      [lemmas3.map (fun l => (l.n, l.code)),
       lemmas4.map (fun l => (l.n, l.code)),
       lemmas5.map (fun l => (l.n, l.code))])
    (refs :=
      [(0, 4), (2, 0), (0, 5), (2, 2), (2, 1), (0, 2), (2, 3), (0, 11), (1, 1)])
    (imports :=
      [(5, 0o311300030341000130410001440100031110),
       (6, 0o131130010434300340241001320410014440200331120),
       (5, 0o133300010441000340310003430100031110),
       (6, 0o131310010243300320414001440240033120300134430),
       (6, 0o213230020412300140144003110310022430400334140),
       (5, 0o324300030341000230410004440100031110),
       (6, 0o343410030412400440243003120430042440100143310),
       (5, 0o324100030344000230410004440300014130), (4, 0o344000030440000440300004430)])
    (CycleCode.dead_cons dead3 <|
      CycleCode.dead_cons dead4 <|
      CycleCode.dead_cons dead5 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S4N0.RA2690
