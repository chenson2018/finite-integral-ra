/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S4N0.RA2955.Base
public import Solution.Catalog.Atoms5.S4N0.RA2955.Part1
public import Solution.Catalog.Atoms5.S4N0.RA2955.Part2
public import Solution.Catalog.Atoms5.S4N0.RA2955.Part3
public import Solution.Catalog.Atoms5.S4N0.RA2955.Part4

/-!
# The refutation of $2955_{3013}$, part 5
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S4N0.RA2955

open Cslib.RelationAlgebra

/-- The lemmas of part 5. -/
def lemmas5 : List CycleCode.ChunkLemma :=
  [⟨6, 0o421120040334100230143001310410014440100213110, 0, 1, 2, 4, [0o00400560132,
    0o10300006451, 0o20300026410, 0o30300006452], [0, 1, 2, 2, 3, 2, 2, 3]⟩,
   ⟨6, 0o421320040334100230143001310410034440100213110, 0, 1, 2, 4, [0o40300036452,
    0o20300026410, 0o30300006452], [0, 1, 2, 1, 2]⟩,
   ⟨6, 0o412130040334100130141002310430014440100311310, 0, 1, 4, 4, [0o50300006504,
    0o60000025146, 0o30300006453], [0, 1, 2]⟩,
   ⟨6, 0o343210030113100410434003140430023340100114310, 0, 1, 4, 4, [0o70100045063,
    0o100300046350, 0o110500650234, 0o50300006543, 0o120000045236], [0, 1, 2, 3, 4]⟩,
   ⟨6, 0o414330040234100120131004310440034340100311410, 0, 1, 4, 3, [0o50200004610,
    0o110500610523], [0, 0, 1]⟩,
   ⟨6, 0o144330010413100440141004110440033440100311410, 0, 1, 3, 4, [0o130400063254,
    0o140300436215, 0o50100004062], [0, 1, 2, 2]⟩]

/-- The networks of the lemmas of part 5 are well formed and occur in no representation. -/
theorem dead5 : ∀ p ∈ lemmas5.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunk _
    (auts := auts)
    (prev :=
      [lemmas1.map (fun l => (l.n, l.code)),
       lemmas2.map (fun l => (l.n, l.code)),
       lemmas3.map (fun l => (l.n, l.code)),
       lemmas4.map (fun l => (l.n, l.code))])
    (refs :=
      [(2, 3), (1, 2), (0, 6), (1, 1), (3, 0), (1, 0), (3, 2), (3, 3), (3, 4), (2, 5), (0, 9),
       (3, 1), (2, 7)])
    (imports :=
      [(6, 0o321210030243100220131001410440023340100111410), (4, 0o144000010440000440100004410),
       (5, 0o334100030142000310410004440100012110), (4, 0o143000010430000440100003310),
       (5, 0o332100030141000310430002440100011310), (4, 0o141000010340000430100001410),
       (5, 0o243100020142000410440003440100012410), (5, 0o312100030114000110440002140100014410),
       (5, 0o213100020124000110440003240100014410),
       (6, 0o341120030134300410341001330410014440100231110),
       (5, 0o311400030342000130410001440100042110), (5, 0o311200030144000110410001440100024110),
       (6, 0o421310040314400230142001110440034440300142430)])
    (CycleCode.dead_cons dead1 <|
      CycleCode.dead_cons dead2 <|
      CycleCode.dead_cons dead3 <|
      CycleCode.dead_cons dead4 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S4N0.RA2955
