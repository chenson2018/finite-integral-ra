/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S2N1.RA0738.Base
public import Solution.Catalog.Atoms5.S2N1.RA0738.Part0
public import Solution.Catalog.Atoms5.S2N1.RA0738.Part9
public import Solution.Catalog.Atoms5.S2N1.RA0738.Part11
public import Solution.Catalog.Atoms5.S2N1.RA0738.Part14
public import Solution.Catalog.Atoms5.S2N1.RA0738.Part16

/-!
# The refutation of $738_{1316}$, part 17
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S2N1.RA738

open Cslib.RelationAlgebra

/-- The lemmas of part 17. -/
def lemmas17 : List CycleCode.ChunkLemma :=
  [⟨6, 0o333430040243400420432004330420034430100432210, 0, 1, 3, 4, [0o00000041326], [0, 0]⟩,
   ⟨6, 0o333430040334200440234004420340033440100423310, 0, 1, 3, 4, [0o00000031246,
    0o10300016432, 0o20200032610], [0, 0, 1, 2, 2]⟩,
   ⟨6, 0o321310040233400220334001440340044440400133330, 0, 1, 3, 2, [0o30200413605,
    0o40300006150, 0o50200423605, 0o60300436205, 0o70300056230, 0o100300046123], [0, 1, 2, 3, 1,
    4, 1, 5, 1]⟩]

/-- The networks of the lemmas of part 17 are well formed and occur in no representation. -/
theorem dead17 : ∀ p ∈ lemmas17.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunk _
    (auts := auts)
    (prev :=
      [lemmas0.map (fun l => (l.n, l.code)),
       lemmas9.map (fun l => (l.n, l.code)),
       lemmas11.map (fun l => (l.n, l.code)),
       lemmas14.map (fun l => (l.n, l.code)),
       lemmas16.map (fun l => (l.n, l.code))])
    (refs :=
      [(4, 0), (1, 0), (2, 4), (0, 22), (3, 0), (0, 16), (0, 19), (1, 3), (4, 1)])
    (imports :=
      [(5, 0o324300040433000230430003430300044440), (5, 0o334400040233000420330003440200034420),
       (5, 0o243400020434000330440004430100033310),
       (6, 0o323440040424400230242004220410033330100332110), (4, 0o244000020440000330100003310),
       (6, 0o322440040424100230342002240410033330100312110),
       (6, 0o223440020334200240242004420410033330100322110),
       (5, 0o112100010244000120440002330400013330), (5, 0o333200040244000420440004330400023330)])
    (CycleCode.dead_cons dead0 <|
      CycleCode.dead_cons dead9 <|
      CycleCode.dead_cons dead11 <|
      CycleCode.dead_cons dead14 <|
      CycleCode.dead_cons dead16 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S2N1.RA738
