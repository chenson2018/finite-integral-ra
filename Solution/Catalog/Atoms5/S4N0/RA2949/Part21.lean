/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S4N0.RA2949.Base
public import Solution.Catalog.Atoms5.S4N0.RA2949.Part2
public import Solution.Catalog.Atoms5.S4N0.RA2949.Part18
public import Solution.Catalog.Atoms5.S4N0.RA2949.Part19
public import Solution.Catalog.Atoms5.S4N0.RA2949.Part20

/-!
# The refutation of $2949_{3013}$, part 21
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S4N0.RA2949

open Cslib.RelationAlgebra

/-- The lemmas of part 21. -/
def lemmas21 : List CycleCode.ChunkLemma :=
  [⟨5, 0o424100040241000220110004410400011140, 0, 1, 4, 1, [0o00100001053, 0o10300005140,
    0o00100001054, 0o20100214053, 0o30200004530, 0o30200003540, 0o10300005130, 0o40200430512,
    0o00200000521], [0, 0, 0, 1, 2, 3, 4, 2, 5, 1, 6, 6, 1, 0, 0, 0, 1, 2, 7, 4, 2, 5, 1, 6, 6, 1,
    0, 0, 0, 2, 8, 8, 2, 8]⟩,
   ⟨5, 0o222100020441000240410002440400011140, 0, 1, 4, 1, [0o00100001052, 0o10300005130,
    0o00100001053, 0o50100413052, 0o60100413052, 0o70100413052, 0o100300015042, 0o30200003520,
    0o30200002530, 0o10300005120], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 2, 2, 2, 2, 3, 4,
    5, 6, 7, 7, 7, 7, 2, 2, 2, 2, 8, 8, 8, 8, 1, 1, 1, 9, 9, 9, 9, 9, 9, 1, 1, 1]⟩,
   ⟨5, 0o144200010411000440430004140200021320, 0, 1, 3, 1, [0o110100432051, 0o120000431025,
    0o130100342051], [0, 1, 2]⟩,
   ⟨5, 0o433100040121000310240003220100011410, 0, 1, 4, 4, [0o140100203154, 0o150400053421,
    0o160300025341, 0o30200003540, 0o170200004530, 0o200100004153, 0o210200142530], [0, 1, 2, 3,
    4, 5, 6]⟩]

/-- The networks of the lemmas of part 21 are well formed and occur in no representation. -/
theorem dead21 : ∀ p ∈ lemmas21.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunk _
    (auts := auts)
    (prev :=
      [lemmas2.map (fun l => (l.n, l.code)),
       lemmas18.map (fun l => (l.n, l.code)),
       lemmas19.map (fun l => (l.n, l.code)),
       lemmas20.map (fun l => (l.n, l.code))])
    (refs :=
      [(2, 0), (0, 0), (3, 0), (2, 2), (3, 1), (3, 2), (3, 3), (3, 4), (1, 3), (3, 5), (3, 6),
       (3, 7), (3, 8), (3, 9), (1, 9), (2, 1), (1, 8), (3, 10)])
    (imports :=
      [(4, 0o414000040410000140100004110), (4, 0o144000010440000440100004410),
       (6, 0o121220010441400240124001410410021240200244120), (4, 0o341000030240000420100001410),
       (6, 0o412420040124200110441002240130044410100221310),
       (6, 0o221120020441400240124001410410011240200244120),
       (6, 0o221220020441400240124001410410021240200244120),
       (6, 0o221320020441400240124001410410031240200244120),
       (5, 0o142400010442000440110002410200042120),
       (6, 0o142140010412100440324002130320012230100414210),
       (6, 0o142420010114200410241002120330044430200221320),
       (6, 0o141210010423400440324001230320023230100144210),
       (6, 0o412130040114100110224002120430014240100314310),
       (6, 0o411410040221400120412001240330041130200142320),
       (5, 0o113200010314000130420003140300024230), (4, 0o441000040340000430100001410),
       (5, 0o114100010324000130420004240100014210),
       (6, 0o324210030324100230314004230240024120100114410)])
    (CycleCode.dead_cons dead2 <|
      CycleCode.dead_cons dead18 <|
      CycleCode.dead_cons dead19 <|
      CycleCode.dead_cons dead20 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S4N0.RA2949
