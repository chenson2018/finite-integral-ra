/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S2N1.RA1162.Base
public import Solution.Catalog.Atoms5.S2N1.RA1162.Part26
public import Solution.Catalog.Atoms5.S2N1.RA1162.Part29
public import Solution.Catalog.Atoms5.S2N1.RA1162.Part50
public import Solution.Catalog.Atoms5.S2N1.RA1162.Part55
public import Solution.Catalog.Atoms5.S2N1.RA1162.Part57
public import Solution.Catalog.Atoms5.S2N1.RA1162.Part59
public import Solution.Catalog.Atoms5.S2N1.RA1162.Part62
public import Solution.Catalog.Atoms5.S2N1.RA1162.Part65
public import Solution.Catalog.Atoms5.S2N1.RA1162.Part66
public import Solution.Catalog.Atoms5.S2N1.RA1162.Part67
public import Solution.Catalog.Atoms5.S2N1.RA1162.Part68

/-!
# The refutation of $1162_{1316}$, part 69
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S2N1.RA1162

open Cslib.RelationAlgebra

/-- The lemmas of part 69. -/
def lemmas69 : List CycleCode.ChunkLemma :=
  [⟨5, 0o422200030222000220220002220400022230, 0, 1, 1, 4, [0o00100032150, 0o00100042150,
    0o10000204315, 0o20400052143], [0, 1, 2, 3]⟩,
   ⟨4, 0o122000010220000220200002220, 0, 1, 3, 3, [0o30400040132, 0o40400041032], [0, 1]⟩,
   ⟨7, 0o143212010424120330243104220222023320220114220302212240, 0, 1, 3, 3, [0o51200210734,
    0o60100061372, 0o70104013672, 0o100100032170], [0, 0, 0, 0, 0, 1, 1, 1, 2, 1, 2, 1, 3, 3, 3,
    3, 3, 3]⟩,
   ⟨7, 0o443221030434210330241304420222023320220221220401142230, 0, 1, 4, 4, [0o51200201734,
    0o60100160372, 0o70104103672, 0o110200230715, 0o100200032710], [0, 0, 0, 0, 0, 1, 1, 2, 1, 2,
    2, 1, 3, 3, 4, 4, 4, 4, 4, 4, 4]⟩,
   ⟨7, 0o142321010443210330421302330222044220220221220401142230, 0, 1, 4, 4, [0o110200320715,
    0o51200301724, 0o60100160273, 0o70104102673, 0o100200032710], [0, 0, 1, 1, 1, 1, 1, 2, 2, 2,
    3, 2, 3, 2, 4, 4, 4, 4, 4, 4]⟩,
   ⟨7, 0o213244020224120120322204240132023210220312420303222240, 0, 1, 3, 3, [0o120100012476,
    0o61300037415, 0o130100315274], [0, 1, 0, 2, 2, 2]⟩,
   ⟨7, 0o443212030124210310423104230222023220220124220302112240, 0, 1, 3, 3, [0o60100061372,
    0o51200310724, 0o140300317642, 0o61100150273, 0o150506712354, 0o160300327601, 0o100100032170],
    [0, 0, 1, 1, 2, 3, 3, 4, 5, 3, 3, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6]⟩,
   ⟨7, 0o434211030232210420232203420122022410220122220301122240, 0, 1, 3, 3, [0o111100451076,
    0o170501704562, 0o200400371524, 0o51400571026, 0o100100043170], [0, 1, 2, 2, 3, 4, 4, 4, 4]⟩,
   ⟨7, 0o212233020223120120422202230142024210220412320404222230, 0, 1, 4, 4, [0o60300037415,
    0o121100012476, 0o131100315274], [0, 1, 1, 2, 2]⟩,
   ⟨7, 0o242132020332220340123202410212012220430424130202222420, 0, 1, 4, 2, [0o20000041507,
    0o200400170635], [0, 0, 1, 0, 0]⟩]

/-- The networks of the lemmas of part 69 are well formed and occur in no representation. -/
theorem dead69 : ∀ p ∈ lemmas69.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunk _
    (auts := auts)
    (prev :=
      [lemmas26.map (fun l => (l.n, l.code)),
       lemmas29.map (fun l => (l.n, l.code)),
       lemmas50.map (fun l => (l.n, l.code)),
       lemmas55.map (fun l => (l.n, l.code)),
       lemmas57.map (fun l => (l.n, l.code)),
       lemmas59.map (fun l => (l.n, l.code)),
       lemmas62.map (fun l => (l.n, l.code)),
       lemmas65.map (fun l => (l.n, l.code)),
       lemmas66.map (fun l => (l.n, l.code)),
       lemmas67.map (fun l => (l.n, l.code)),
       lemmas68.map (fun l => (l.n, l.code))])
    (refs :=
      [(2, 1), (10, 4), (8, 0), (10, 7), (5, 0), (3, 3), (10, 0), (9, 6), (0, 0), (6, 39),
       (10, 3), (9, 17), (9, 19), (7, 13), (4, 16), (1, 45), (10, 1)])
    (imports :=
      [(5, 0o222200020222000220340002240100022310),
       (6, 0o222220020223100220424002230240024220300213340),
       (5, 0o342200040222000320220002220400022230), (5, 0o431100030222000420220001220100012210),
       (5, 0o342200040222000320220002220100022210),
       (6, 0o221240020432300230421001430210022220200341120),
       (6, 0o242320020134200310242002420220043320100222210),
       (7, 0o132344010422320430214202220422042130220343220103222210),
       (5, 0o222200020222000220430002230400022430),
       (6, 0o222230020212400220431002130410022430200431120),
       (6, 0o422330030224300220212002220210043120400442130),
       (7, 0o242232020321440340124202210422021230220433220102322210),
       (7, 0o243212020214320320414204130142023110420143330202222220),
       (7, 0o112344010321230140222402220232041220230322420103432410),
       (6, 0o214220020222200120243003220210022320400224130),
       (7, 0o432212030424310430211202220243023120320141340202124220),
       (6, 0o224120020322100240222003220220012220400212230)])
    (CycleCode.dead_cons dead26 <|
      CycleCode.dead_cons dead29 <|
      CycleCode.dead_cons dead50 <|
      CycleCode.dead_cons dead55 <|
      CycleCode.dead_cons dead57 <|
      CycleCode.dead_cons dead59 <|
      CycleCode.dead_cons dead62 <|
      CycleCode.dead_cons dead65 <|
      CycleCode.dead_cons dead66 <|
      CycleCode.dead_cons dead67 <|
      CycleCode.dead_cons dead68 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S2N1.RA1162
