/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S2N1.RA0584.Base
public import Solution.Catalog.Atoms5.S2N1.RA0584.Part5
public import Solution.Catalog.Atoms5.S2N1.RA0584.Part6
public import Solution.Catalog.Atoms5.S2N1.RA0584.Part8

/-!
# The refutation of $584_{1316}$, part 9
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S2N1.RA584

open Cslib.RelationAlgebra

/-- The lemmas of part 9. -/
def lemmas9 : List CycleCode.ChunkLemma :=
  [⟨4, 0o222000020220000220200002220, 0, 1, 1, 3, [0o00300014032, 0o10200031420, 0o10200021430,
    0o20100003241], [0, 1, 2, 3]⟩,
   ⟨4, 0o422000030220000220200002220, 0, 1, 1, 3, [0o30100013240, 0o40100013240, 0o51100023140],
    [0, 1, 2]⟩,
   ⟨4, 0o244000020440000330400003330, 0, 1, 1, 3, [0o60300014032, 0o70300014032], [0, 1]⟩,
   ⟨4, 0o432000030320000440400002230, 0, 1, 3, 4, [0o100300014230, 0o110300014320,
    0o120300004132], [0, 1, 2]⟩,
   ⟨4, 0o434000030340000440300003340, 0, 1, 4, 4, [0o130100001342, 0o140200003412,
    0o141200012403, 0o120300004132, 0o150300034102, 0o130000012034, 0o160300014320,
    0o120000003204], [0, 1, 2, 3, 4, 5, 6, 7]⟩]

/-- The networks of the lemmas of part 9 are well formed and occur in no representation. -/
theorem dead9 : ∀ p ∈ lemmas9.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunk _
    (auts := auts)
    (prev :=
      [lemmas5.map (fun l => (l.n, l.code)),
       lemmas6.map (fun l => (l.n, l.code)),
       lemmas8.map (fun l => (l.n, l.code))])
    (refs :=
      [(2, 0), (2, 1), (1, 0), (2, 2), (2, 3), (0, 3), (2, 5), (2, 4), (2, 6), (2, 7), (1, 1),
       (2, 9), (2, 8), (0, 9), (2, 10)])
    (imports :=
      [(5, 0o422200030122000210220002220200022220), (5, 0o242200020422000330210002220200022120),
       (4, 0o242000020420000330300002240), (5, 0o224200020422000230220003220100022210),
       (5, 0o224200020442000230220003320100022210), (5, 0o423200030232000220320004440100022210),
       (5, 0o443300030144000310330004340200043420), (5, 0o443300030133000310330004440200044420),
       (5, 0o344400040144000310320003340200033220), (5, 0o344400040144000310420003330200033220),
       (4, 0o444000030440000330400003330), (5, 0o434300030434000430340003440100043310),
       (5, 0o344300040434000330410003430400043130), (5, 0o434400030434000430340003440300033340),
       (5, 0o344300040433000330440003430400044330)])
    (CycleCode.dead_cons dead5 <|
      CycleCode.dead_cons dead6 <|
      CycleCode.dead_cons dead8 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S2N1.RA584
