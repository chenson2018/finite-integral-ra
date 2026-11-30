/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S4N0.RA2955.Base
public import Solution.Catalog.Atoms5.S4N0.RA2955.Part0
public import Solution.Catalog.Atoms5.S4N0.RA2955.Part1
public import Solution.Catalog.Atoms5.S4N0.RA2955.Part2

/-!
# The refutation of $2955_{3013}$, part 3
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S4N0.RA2955

open Cslib.RelationAlgebra

/-- The lemmas of part 3. -/
def lemmas3 : List CycleCode.ChunkLemma :=
  [⟨6, 0o414130040214400120133004110310014330100343110, 0, 1, 2, 3, [0o00400062410,
    0o10000005146, 0o20400061042, 0o30000013546], [0, 1, 2, 2, 3, 0, 1]⟩,
   ⟨6, 0o424130040214400220133004110310014330100343110, 0, 1, 2, 3, [0o00400062410,
    0o10000005146, 0o20400061042], [0, 0, 1, 2, 2, 2, 0, 1]⟩,
   ⟨6, 0o241120020334100430143001310410014440100213110, 0, 1, 2, 4, [0o40200042615,
    0o50300026410, 0o60300006351], [0, 1, 1, 2, 1, 1]⟩,
   ⟨6, 0o321210030243100220131001410440023340100111410, 0, 1, 4, 3, [0o70100235061,
    0o100300006452], [0, 1]⟩,
   ⟨6, 0o143210010132400410124003310440022240100144410, 0, 1, 4, 3, [0o110400263401,
    0o120400064305, 0o130400064301], [0, 1, 2, 2, 2]⟩,
   ⟨6, 0o341120030134300410341001330410014440100231110, 0, 1, 2, 4, [0o50300036210], [0]⟩,
   ⟨6, 0o321140030243100220131001410440013340100411410, 0, 1, 4, 3, [0o140400064315], [0]⟩,
   ⟨6, 0o421310040314400230142001110440034440300142430, 0, 1, 1, 4, [0o150000534206,
    0o100100005260, 0o10000004206, 0o160000453206], [0, 1, 2, 1, 3, 1]⟩]

/-- The networks of the lemmas of part 3 are well formed and occur in no representation. -/
theorem dead3 : ∀ p ∈ lemmas3.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunk _
    (auts := auts)
    (prev :=
      [lemmas0.map (fun l => (l.n, l.code)),
       lemmas1.map (fun l => (l.n, l.code)),
       lemmas2.map (fun l => (l.n, l.code))])
    (refs :=
      [(1, 3), (2, 1), (1, 4), (1, 2), (1, 5), (1, 6), (2, 2), (0, 11), (2, 0), (0, 12), (1, 7),
       (1, 8), (1, 10), (0, 26), (0, 27)])
    (imports :=
      [(5, 0o213200020131000110440003340100021410), (4, 0o143000010430000440100003310),
       (5, 0o322200030143000210410002440100023110), (5, 0o314300030122000110410004240100032110),
       (5, 0o314200030141000110440004440100021410), (5, 0o334100030142000310410004440100012110),
       (4, 0o144000010440000440100004410), (6, 0o114140010212300120132004110410012340300432130),
       (4, 0o141000010340000430100001410), (6, 0o113440010314300130142003110420044440100432210),
       (5, 0o134400010141000310440004440100041410), (5, 0o334300030142000310420004440100032210),
       (5, 0o123300010233000220320003330100033210),
       (6, 0o241120020312100430141001110430012440100211310),
       (6, 0o431410040211200320123001110430041240100123310)])
    (CycleCode.dead_cons dead0 <|
      CycleCode.dead_cons dead1 <|
      CycleCode.dead_cons dead2 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S4N0.RA2955
