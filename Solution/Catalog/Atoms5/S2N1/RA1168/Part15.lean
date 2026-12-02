/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S2N1.RA1168.Base
public import Solution.Catalog.Atoms5.S2N1.RA1168.Part0
public import Solution.Catalog.Atoms5.S2N1.RA1168.Part1
public import Solution.Catalog.Atoms5.S2N1.RA1168.Part2
public import Solution.Catalog.Atoms5.S2N1.RA1168.Part3
public import Solution.Catalog.Atoms5.S2N1.RA1168.Part5
public import Solution.Catalog.Atoms5.S2N1.RA1168.Part6
public import Solution.Catalog.Atoms5.S2N1.RA1168.Part8
public import Solution.Catalog.Atoms5.S2N1.RA1168.Part10
public import Solution.Catalog.Atoms5.S2N1.RA1168.Part11
public import Solution.Catalog.Atoms5.S2N1.RA1168.Part13
public import Solution.Catalog.Atoms5.S2N1.RA1168.Part14

/-!
# The refutation of $1168_{1316}$, part 15
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S2N1.RA1168

open Cslib.RelationAlgebra

/-- The lemmas of part 15. -/
def lemmas15 : List CycleCode.ChunkLemma :=
  [⟨7, 0o322241040322240240233402220223022420310324240201334120, 0, 1, 2, 2, [0o01607253604,
    0o11607523604], [0, 1]⟩,
   ⟨6, 0o232210020224300420224002220210023220100143110, 0, 1, 2, 4, [0o21606135240,
    0o30200043651, 0o40104032561, 0o50400462130], [0, 1, 2, 3]⟩,
   ⟨6, 0o222330020422100230221002220210042220400411130, 0, 1, 2, 2, [0o61300536014,
    0o70100015260, 0o101401364250, 0o70100015360], [0, 1, 2, 3]⟩,
   ⟨6, 0o312410040214200120324002140310033240200123120, 0, 1, 2, 2, [0o111201230645,
    0o120300046130, 0o120300036041], [0, 1, 1, 2, 2]⟩,
   ⟨6, 0o332110040322300440324002240340012240200143320, 0, 1, 2, 2, [0o130202401635,
    0o140505624103, 0o151405461230, 0o71400064125], [0, 1, 2, 3]⟩,
   ⟨6, 0o242240020224300320224002220210023220100343110, 0, 1, 2, 4, [0o161606312504,
    0o170004052316, 0o50400462130], [0, 1, 2]⟩,
   ⟨6, 0o322440040322400240221002220210032220300331140, 0, 1, 2, 2, [0o201301456320,
    0o70100051360, 0o211003210456], [0, 1, 2, 1]⟩,
   ⟨6, 0o444430030344200340143003310420033330200424220, 0, 1, 2, 2, [0o221205340621,
    0o231505604321, 0o240203124650, 0o250400461203], [0, 1, 2, 3]⟩,
   ⟨7, 0o113112010222440120341304240221012320210131220302341140, 0, 1, 2, 2, [0o260300407352,
    0o271000452107, 0o300100651470, 0o70100051270, 0o311300217365], [0, 0, 1, 2, 3, 3, 4]⟩]

/-- The networks of the lemmas of part 15 are well formed and occur in no representation. -/
theorem dead15 : ∀ p ∈ lemmas15.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunk _
    (auts := auts)
    (prev :=
      [lemmas0.map (fun l => (l.n, l.code)),
       lemmas1.map (fun l => (l.n, l.code)),
       lemmas2.map (fun l => (l.n, l.code)),
       lemmas3.map (fun l => (l.n, l.code)),
       lemmas5.map (fun l => (l.n, l.code)),
       lemmas6.map (fun l => (l.n, l.code)),
       lemmas8.map (fun l => (l.n, l.code)),
       lemmas10.map (fun l => (l.n, l.code)),
       lemmas11.map (fun l => (l.n, l.code)),
       lemmas13.map (fun l => (l.n, l.code)),
       lemmas14.map (fun l => (l.n, l.code))])
    (refs :=
      [(10, 0), (10, 1), (7, 17), (5, 16), (10, 6), (0, 7), (9, 1), (6, 1), (10, 2), (10, 3),
       (3, 18), (10, 7), (8, 10), (4, 27), (7, 21), (10, 5), (9, 8), (10, 9), (4, 14), (9, 11),
       (10, 8), (0, 13), (4, 9), (2, 4), (1, 23), (10, 4)])
    (imports :=
      [(7, 0o134121010222130420233403220242012420120214310401432230),
       (7, 0o314321040223340120221303220242044220120241310401342230),
       (7, 0o311112040222410120322301240221012220210132220402141130),
       (6, 0o432110030212400420142002110340012340200132320),
       (7, 0o322244040311210240241202120212021320120321110403122230),
       (6, 0o124230010341200240221003320210021220400421130),
       (6, 0o214420020312400140224003120410032230200233120),
       (5, 0o422400030223000220310002240200034120),
       (7, 0o222233020442210230341202340221022320210421220404121130),
       (7, 0o322244040311120240322102140221021220210312220303211140),
       (5, 0o342200040222000320220002220400022230),
       (7, 0o243142020324340340223104220221013220210344220402311130),
       (7, 0o423113030132220210234404420233012420220123420304234240),
       (7, 0o431241030222440420222201220322022240330332240301322440),
       (7, 0o131121010224320420221401220212013220320241140301232240),
       (7, 0o322244040313120240242102120221024320210312220303211140),
       (7, 0o242224020324230340122302210342023240210222320103442110),
       (7, 0o221324020212230220424201130442042230340223340103422310),
       (7, 0o334133040341130440223303320222011220220414220304442240),
       (7, 0o243333020221220320232204220433041430130422410304224440),
       (7, 0o414133030332320140323203440332012240120444410304222240),
       (6, 0o344230040242100320323003340210022220400414130),
       (6, 0o313240040213100120314004140220024120200313220),
       (6, 0o231430020233100420214001420420034130200413220),
       (6, 0o111420010421400130123001210430031230200234420),
       (7, 0o132124010232120420221402420331012240320211440103231210)])
    (CycleCode.dead_cons dead0 <|
      CycleCode.dead_cons dead1 <|
      CycleCode.dead_cons dead2 <|
      CycleCode.dead_cons dead3 <|
      CycleCode.dead_cons dead5 <|
      CycleCode.dead_cons dead6 <|
      CycleCode.dead_cons dead8 <|
      CycleCode.dead_cons dead10 <|
      CycleCode.dead_cons dead11 <|
      CycleCode.dead_cons dead13 <|
      CycleCode.dead_cons dead14 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S2N1.RA1168
