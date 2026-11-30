/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S4N0.RA2955.Base
public import Solution.Catalog.Atoms5.S4N0.RA2955.Part2
public import Solution.Catalog.Atoms5.S4N0.RA2955.Part4
public import Solution.Catalog.Atoms5.S4N0.RA2955.Part5

/-!
# The refutation of $2955_{3013}$, part 6
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S4N0.RA2955

open Cslib.RelationAlgebra

/-- The lemmas of part 6. -/
def lemmas6 : List CycleCode.ChunkLemma :=
  [⟨5, 0o311100030431000140440001340300011430, 0, 1, 1, 4, [0o00500513024, 0o10500510324,
    0o20100034150, 0o30000043025, 0o40300145230, 0o50500513024, 0o60100342150, 0o70100004250,
    0o100400154230], [0, 1, 2, 3, 4, 5, 6, 7, 8, 7]⟩]

/-- The networks of the lemmas of part 6 are well formed and occur in no representation. -/
theorem dead6 : ∀ p ∈ lemmas6.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunk _
    (auts := auts)
    (prev :=
      [lemmas2.map (fun l => (l.n, l.code)),
       lemmas4.map (fun l => (l.n, l.code)),
       lemmas5.map (fun l => (l.n, l.code))])
    (refs :=
      [(2, 0), (2, 2), (1, 0), (1, 1), (2, 5), (2, 1), (2, 3), (0, 0), (2, 4)])
    (imports :=
      [(6, 0o421120040334100230143001310410014440100213110),
       (6, 0o412130040334100130141002310430014440100311310),
       (5, 0o332100030141000310430002440100011310), (5, 0o311200030144000110410001440100024110),
       (6, 0o144330010413100440141004110440033440100311410),
       (6, 0o421320040334100230143001310410034440100213110),
       (6, 0o343210030113100410434003140430023340100114310), (4, 0o141000010340000430100001410),
       (6, 0o414330040234100120131004310440034340100311410)])
    (CycleCode.dead_cons dead2 <|
      CycleCode.dead_cons dead4 <|
      CycleCode.dead_cons dead5 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S4N0.RA2955
