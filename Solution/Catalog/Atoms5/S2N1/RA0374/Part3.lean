/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S2N1.RA0374.Base
public import Solution.Catalog.Atoms5.S2N1.RA0374.Part0
public import Solution.Catalog.Atoms5.S2N1.RA0374.Part1
public import Solution.Catalog.Atoms5.S2N1.RA0374.Part2

/-!
# The refutation of $374_{1316}$, part 3
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S2N1.RA374

open Cslib.RelationAlgebra

/-- The lemmas of part 3. -/
def lemmas3 : List CycleCode.ChunkLemma :=
  [⟨6, 0o322410040221100220111002210210031120100111110, 0, 1, 4, 4, [0o00000054316,
    0o00100054360, 0o10100003461, 0o20100023461, 0o10100004361, 0o30100054361, 0o40400063451,
    0o50100004361], [0, 1, 2, 2, 3, 4, 4, 4, 5, 6, 7, 7, 7]⟩,
   ⟨6, 0o422140030224100220111002210210013120100311110, 0, 1, 4, 4, [0o10000003506,
    0o60300036514, 0o10100003561, 0o70100035461, 0o100100451263, 0o20100023561, 0o10100005361,
    0o110400063541, 0o50100005361, 0o120400063541, 0o120100045361], [0, 1, 2, 0, 3, 2, 4, 5, 6, 7,
    8, 6, 9, 8, 6, 10, 8]⟩,
   ⟨6, 0o324210040212100220211003120110022110400111130, 0, 1, 4, 2, [0o130100003261], [0, 0, 0,
    0]⟩,
   ⟨6, 0o412240030422100130211002220110022110400311130, 0, 1, 4, 2, [0o130100003261], [0, 0, 0,
    0, 0, 0]⟩,
   ⟨6, 0o243130020341400340231004320410011430400431130, 0, 1, 4, 2, [0o130100005461], [0]⟩]

/-- The networks of the lemmas of part 3 are well formed and occur in no representation. -/
theorem dead3 : ∀ p ∈ lemmas3.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunk _
    (auts := auts)
    (prev :=
      [lemmas0.map (fun l => (l.n, l.code)),
       lemmas1.map (fun l => (l.n, l.code)),
       lemmas2.map (fun l => (l.n, l.code))])
    (refs :=
      [(1, 3), (2, 0), (1, 4), (1, 5), (1, 6), (2, 2), (1, 2), (1, 7), (0, 19), (1, 8), (1, 9),
       (2, 1)])
    (imports :=
      [(5, 0o324100040211000220110003110300011140), (4, 0o211000020410000130400001130),
       (5, 0o124200010231000220410003430400021130), (5, 0o321400040231000220410001430400031130),
       (5, 0o344400040221000320410003230400031130), (4, 0o241000020410000330400001130),
       (5, 0o121200010241000220140001310300021340), (5, 0o221100020421000230440001230400011330),
       (6, 0o342420040122200310231002220410032430400221130),
       (5, 0o321400040221000220410001230400031130), (5, 0o324400040221000220410003230400031130),
       (4, 0o211000020110000110200001120)])
    (CycleCode.dead_cons dead0 <|
      CycleCode.dead_cons dead1 <|
      CycleCode.dead_cons dead2 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S2N1.RA374
