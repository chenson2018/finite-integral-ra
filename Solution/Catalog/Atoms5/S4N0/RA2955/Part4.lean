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

/-!
# The refutation of $2955_{3013}$, part 4
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S4N0.RA2955

open Cslib.RelationAlgebra

/-- The lemmas of part 4. -/
def lemmas4 : List CycleCode.ChunkLemma :=
  [⟨5, 0o332100030141000310430002440100011310, 0, 1, 4, 4, [0o00500514023, 0o10500514023], [0,
    1]⟩,
   ⟨5, 0o311200030144000110410001440100024110, 0, 1, 2, 4, [0o20400052314, 0o30300005314,
    0o40400052310, 0o50400053214], [0, 1, 2, 3]⟩,
   ⟨5, 0o243100020142000410440003440100012410, 0, 1, 4, 3, [0o60500540132], [0]⟩,
   ⟨5, 0o312100030114000110440002140100014410, 0, 1, 4, 3, [0o70400154032], [0]⟩,
   ⟨5, 0o213100020124000110440003240100014410, 0, 1, 3, 4, [0o100100004052], [0]⟩]

/-- The networks of the lemmas of part 4 are well formed and occur in no representation. -/
theorem dead4 : ∀ p ∈ lemmas4.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunk _
    (auts := auts)
    (prev :=
      [lemmas1.map (fun l => (l.n, l.code)),
       lemmas2.map (fun l => (l.n, l.code)),
       lemmas3.map (fun l => (l.n, l.code))])
    (refs :=
      [(2, 0), (2, 1), (0, 0), (1, 1), (0, 5), (2, 2), (2, 4), (2, 6), (1, 0)])
    (imports :=
      [(6, 0o414130040214400120133004110310014330100343110),
       (6, 0o424130040214400220133004110310014330100343110),
       (5, 0o314100030141000110430004440100011310), (4, 0o143000010430000440100003310),
       (5, 0o314200030141000110440004440100021410),
       (6, 0o241120020334100430143001310410014440100213110),
       (6, 0o143210010132400410124003310440022240100144410),
       (6, 0o321140030243100220131001410440013340100411410), (4, 0o141000010340000430100001410)])
    (CycleCode.dead_cons dead1 <|
      CycleCode.dead_cons dead2 <|
      CycleCode.dead_cons dead3 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S4N0.RA2955
