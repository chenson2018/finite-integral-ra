/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S2N1.RA0722.Base
public import Solution.Catalog.Atoms5.S2N1.RA0722.Part0
public import Solution.Catalog.Atoms5.S2N1.RA0722.Part1
public import Solution.Catalog.Atoms5.S2N1.RA0722.Part2

/-!
# The refutation of $722_{1316}$, part 3
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S2N1.RA722

open Cslib.RelationAlgebra

/-- The lemmas of part 3. -/
def lemmas3 : List CycleCode.ChunkLemma :=
  [⟨6, 0o222130020113100210123002110310014240100414110, 0, 1, 1, 1, [0o00200054612], [0]⟩,
   ⟨6, 0o222340020113100210411002130210044120300311140, 0, 1, 4, 1, [0o10400064105], [0]⟩,
   ⟨6, 0o411310030214100120443001130210043320400114130, 0, 1, 2, 2, [0o20400061503], [0]⟩,
   ⟨6, 0o111320010114400110412001130220043120400232230, 0, 1, 1, 3, [0o30300006015,
    0o40400061032, 0o50500653214, 0o60400460123], [0, 1, 1, 0, 1, 2, 0, 3]⟩,
   ⟨6, 0o123410010423100230342004240320034340100112210, 0, 1, 3, 4, [0o30100004062], [0]⟩,
   ⟨6, 0o211310020233400120124001410230044220100133410, 0, 1, 3, 4, [0o70100024561,
    0o100100004163, 0o30100003261], [0, 1, 2, 2]⟩,
   ⟨6, 0o111320010341400140143001310140041310100234310, 0, 1, 2, 2, [0o110000014036,
    0o10300016430], [0, 1, 1]⟩]

/-- The networks of the lemmas of part 3 are well formed and occur in no representation. -/
theorem dead3 : ∀ p ∈ lemmas3.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunk _
    (auts := auts)
    (prev :=
      [lemmas0.map (fun l => (l.n, l.code)),
       lemmas1.map (fun l => (l.n, l.code)),
       lemmas2.map (fun l => (l.n, l.code))])
    (refs :=
      [(1, 0), (1, 1), (1, 2), (2, 0), (1, 3), (0, 5), (0, 6), (0, 12), (1, 6), (1, 10)])
    (imports :=
      [(5, 0o241200020131000310110001410400021130), (5, 0o213100020312000140340004140300012340),
       (5, 0o242200020443000330110002310400024130), (4, 0o132000010320000440400002230),
       (5, 0o312200040412000130220002120400022230),
       (6, 0o443310030113100310411004130210044120300111140),
       (6, 0o344110040133400310322003440210014220300132140),
       (6, 0o431310030413200430233001120330044440400124430),
       (5, 0o313300040342000140320004340200042220), (5, 0o113200010432000130420004430200022220)])
    (CycleCode.dead_cons dead0 <|
      CycleCode.dead_cons dead1 <|
      CycleCode.dead_cons dead2 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S2N1.RA722
