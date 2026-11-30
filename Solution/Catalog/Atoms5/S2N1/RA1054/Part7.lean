/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S2N1.RA1054.Base
public import Solution.Catalog.Atoms5.S2N1.RA1054.Part3
public import Solution.Catalog.Atoms5.S2N1.RA1054.Part5
public import Solution.Catalog.Atoms5.S2N1.RA1054.Part6

/-!
# The refutation of $1054_{1316}$, part 7
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S2N1.RA1054

open Cslib.RelationAlgebra

/-- The lemmas of part 7. -/
def lemmas7 : List CycleCode.ChunkLemma :=
  [⟨6, 0o221110020234400220433001430110013410400134130, 0, 1, 2, 4, [0o00300006102,
    0o00300006105, 0o10100013065, 0o20300006405], [0, 0, 0, 0, 0, 0, 1, 2, 1, 3]⟩,
   ⟨6, 0o223330020211100220344004140110041310400413130, 0, 1, 4, 2, [0o20200005641,
    0o01300006014, 0o01300006012], [0, 1, 2, 2, 1, 1, 2, 2, 2, 1, 1, 1]⟩,
   ⟨6, 0o143330010212100320323004140310042240300414140, 0, 1, 2, 1, [0o01000003516,
    0o20200003640, 0o20000003016, 0o01300006504, 0o30400060415, 0o40100021064, 0o50400060415], [0,
    1, 0, 2, 0, 1, 1, 0, 2, 3, 4, 5, 6, 3]⟩,
   ⟨6, 0o121210010314100240323001140310023240400114130, 0, 1, 2, 1, [0o20200003650,
    0o40300046510, 0o60200015630, 0o70400061042], [0, 1, 0, 1, 2, 1, 3, 3]⟩,
   ⟨6, 0o423240030114100210321004140310023240300311140, 0, 1, 2, 4, [0o20200001630], [0, 0, 0]⟩,
   ⟨6, 0o221110020233300220433001430110014410400144130, 0, 1, 2, 4, [0o00300006102,
    0o00300006105, 0o20000004036], [0, 0, 0, 0, 0, 0, 1, 2]⟩]

/-- The networks of the lemmas of part 7 are well formed and occur in no representation. -/
theorem dead7 : ∀ p ∈ lemmas7.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunk _
    (auts := auts)
    (prev :=
      [lemmas3.map (fun l => (l.n, l.code)),
       lemmas5.map (fun l => (l.n, l.code)),
       lemmas6.map (fun l => (l.n, l.code))])
    (refs :=
      [(2, 0), (1, 0), (2, 1), (0, 1), (1, 5), (0, 0), (1, 7), (1, 6)])
    (imports :=
      [(4, 0o424000030410000230100003110), (5, 0o443100030312000340210004120300012140),
       (4, 0o323000040420000230100004210), (5, 0o241100020144000310210001320400013130),
       (5, 0o314100040312000140210003120400012130), (5, 0o231100020144000410210001320400013130),
       (5, 0o212400020321000140320002240300031240), (5, 0o123300010434000230110004410100043110)])
    (CycleCode.dead_cons dead3 <|
      CycleCode.dead_cons dead5 <|
      CycleCode.dead_cons dead6 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S2N1.RA1054
