/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S2N1.RA1260.Base
public import Solution.Catalog.Atoms5.S2N1.RA1260.Part2
public import Solution.Catalog.Atoms5.S2N1.RA1260.Part4
public import Solution.Catalog.Atoms5.S2N1.RA1260.Part6
public import Solution.Catalog.Atoms5.S2N1.RA1260.Part7
public import Solution.Catalog.Atoms5.S2N1.RA1260.Part8
public import Solution.Catalog.Atoms5.S2N1.RA1260.Part9
public import Solution.Catalog.Atoms5.S2N1.RA1260.Part10
public import Solution.Catalog.Atoms5.S2N1.RA1260.Part11

/-!
# The refutation of $1260_{1316}$, part 12
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S2N1.RA1260

open Cslib.RelationAlgebra

/-- The lemmas of part 12. -/
def lemmas12 : List CycleCode.ChunkLemma :=
  [⟨5, 0o222200020223000220320002240400024230, 0, 1, 2, 4, [0o00300005420, 0o10000302415,
    0o20300015243, 0o30100302451, 0o40000042305, 0o50000420315, 0o60400451203, 0o70400451203,
    0o100400251034, 0o110300125403, 0o120100320451], [0, 1, 2, 0, 3, 4, 5, 6, 7, 8, 9, 10]⟩,
   ⟨5, 0o222300020232000220320002440300042240, 0, 1, 2, 2, [0o00300005320, 0o10500532410,
    0o10500523410], [0, 0, 1, 2]⟩,
   ⟨5, 0o222200020232000220330002440300022440, 0, 1, 3, 2, [0o130000034205, 0o140000412305,
    0o150400053214, 0o00300005432, 0o160100012354, 0o170400253410, 0o110000120435,
    0o200100120453], [0, 1, 2, 3, 4, 5, 6, 7]⟩,
   ⟨5, 0o224200020223000220320003240400024230, 0, 1, 2, 2, [0o00300005420, 0o20100014253,
    0o10200302514, 0o210300035410, 0o220400352014, 0o230500530214], [0, 1, 2, 0, 3, 4, 5]⟩,
   ⟨5, 0o224400020223000220320003240400034230, 0, 1, 2, 2, [0o00300005432, 0o240000130245,
    0o250000130245, 0o260000401235, 0o270200041532, 0o300000304125, 0o310200104523], [0, 1, 2, 3,
    4, 5, 6]⟩]

/-- The networks of the lemmas of part 12 are well formed and occur in no representation. -/
theorem dead12 : ∀ p ∈ lemmas12.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunk _
    (auts := auts)
    (prev :=
      [lemmas2.map (fun l => (l.n, l.code)),
       lemmas4.map (fun l => (l.n, l.code)),
       lemmas6.map (fun l => (l.n, l.code)),
       lemmas7.map (fun l => (l.n, l.code)),
       lemmas8.map (fun l => (l.n, l.code)),
       lemmas9.map (fun l => (l.n, l.code)),
       lemmas10.map (fun l => (l.n, l.code)),
       lemmas11.map (fun l => (l.n, l.code))])
    (refs :=
      [(5, 0), (7, 1), (7, 2), (7, 4), (1, 19), (4, 0), (7, 0), (6, 9), (4, 1), (7, 3), (3, 12),
       (0, 0), (5, 3), (6, 10), (4, 9), (2, 31), (7, 5), (2, 2), (7, 6), (3, 18), (7, 7), (3, 13),
       (7, 8), (5, 4), (2, 32), (5, 5)])
    (imports :=
      [(4, 0o222000020220000220200002220), (6, 0o322220040223200220232002220230024420300222440),
       (6, 0o322240040342200240232002320220022420200322220),
       (6, 0o322420040222300220223002220320032240400244230),
       (5, 0o222300020223000220310002240200044120),
       (6, 0o222240020223300220432002230210024420300342140),
       (6, 0o222220020442200230442002330220022320400222230),
       (6, 0o322220040442200230442002330220022320400222230),
       (6, 0o332220040422300430422002230420022230200242220),
       (6, 0o432420030322200440223002220220032220400224230),
       (6, 0o232420020223300420223002220320034240400244230),
       (5, 0o222100020223000220310002240300014140),
       (6, 0o222240020443200230231002320210024420300321140),
       (6, 0o324420040312400240232003120320032440200232220),
       (6, 0o442320030442200330222002320220042220400222230),
       (6, 0o222330020232400220232002420220042420300432240),
       (6, 0o432240030322200440232002220320022440300322240),
       (5, 0o422300030422000230420002230400042230),
       (6, 0o223220020322200240232004220320022440300222240),
       (6, 0o223240020322200240232004220320022440300322240),
       (6, 0o244320020322200340232003220220042420300222240),
       (6, 0o244320020322200340232003220220042420400222230),
       (6, 0o442220030324200340422002230220023220400222230),
       (6, 0o332420040432200430224002420320032240200223220),
       (6, 0o322220040332200240422002430420022230400222230),
       (6, 0o432420030322400440322002240320032240200232220)])
    (CycleCode.dead_cons dead2 <|
      CycleCode.dead_cons dead4 <|
      CycleCode.dead_cons dead6 <|
      CycleCode.dead_cons dead7 <|
      CycleCode.dead_cons dead8 <|
      CycleCode.dead_cons dead9 <|
      CycleCode.dead_cons dead10 <|
      CycleCode.dead_cons dead11 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S2N1.RA1260
