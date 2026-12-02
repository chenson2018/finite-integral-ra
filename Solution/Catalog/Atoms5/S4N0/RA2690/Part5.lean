/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S4N0.RA2690.Base
public import Solution.Catalog.Atoms5.S4N0.RA2690.Part1
public import Solution.Catalog.Atoms5.S4N0.RA2690.Part3
public import Solution.Catalog.Atoms5.S4N0.RA2690.Part4

/-!
# The refutation of $2690_{3013}$, part 5
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S4N0.RA2690

open Cslib.RelationAlgebra

/-- The lemmas of part 5. -/
def lemmas5 : List CycleCode.ChunkLemma :=
  [⟨6, 0o131130010434300340241001320410014440200331120, 0, 1, 4, 4, [0o00400064135,
    0o10300036215], [0, 1]⟩,
   ⟨6, 0o213230020412300140144003110310022430400334140, 0, 1, 2, 4, [0o20300006312,
    0o30400064032, 0o00300046312, 0o40000051326, 0o20100005263], [0, 0, 0, 0, 0, 0, 1, 1, 2, 2, 3,
    4]⟩,
   ⟨6, 0o131310010243300320414001440240033120300134430, 0, 1, 4, 4, [0o50200042605,
    0o00400062035, 0o60100032065, 0o70100041065], [0, 1, 2, 3]⟩,
   ⟨6, 0o343410030412400440243003120430042440100143310, 0, 1, 3, 3, [0o20000005216,
    0o100200004602, 0o40400063504, 0o110100001562, 0o20300006045], [0, 1, 2, 3, 4, 3]⟩]

/-- The networks of the lemmas of part 5 are well formed and occur in no representation. -/
theorem dead5 : ∀ p ∈ lemmas5.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunk _
    (auts := auts)
    (prev :=
      [lemmas1.map (fun l => (l.n, l.code)),
       lemmas3.map (fun l => (l.n, l.code)),
       lemmas4.map (fun l => (l.n, l.code))])
    (refs :=
      [(1, 6), (1, 2), (2, 0), (1, 7), (1, 8), (1, 9), (0, 3), (0, 4), (2, 2), (1, 14)])
    (imports :=
      [(5, 0o442100040441000440410002440300011130), (5, 0o324300030341000230410004440100031110),
       (4, 0o341000030410000440300001130), (5, 0o324100030341000230410004440100011110),
       (5, 0o213100020434000140130003310400014340), (5, 0o423100040341000230410003440100011110),
       (5, 0o443300040441000440410003440100031110), (5, 0o334100030343000330410004440200013120),
       (4, 0o141000010310000430300001130), (5, 0o113300010434000140430003340200034320)])
    (CycleCode.dead_cons dead1 <|
      CycleCode.dead_cons dead3 <|
      CycleCode.dead_cons dead4 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S4N0.RA2690
