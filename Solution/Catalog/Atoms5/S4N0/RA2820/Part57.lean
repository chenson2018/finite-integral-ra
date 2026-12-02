/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S4N0.RA2820.Base
public import Solution.Catalog.Atoms5.S4N0.RA2820.Part1
public import Solution.Catalog.Atoms5.S4N0.RA2820.Part2
public import Solution.Catalog.Atoms5.S4N0.RA2820.Part4
public import Solution.Catalog.Atoms5.S4N0.RA2820.Part5
public import Solution.Catalog.Atoms5.S4N0.RA2820.Part8
public import Solution.Catalog.Atoms5.S4N0.RA2820.Part10
public import Solution.Catalog.Atoms5.S4N0.RA2820.Part17
public import Solution.Catalog.Atoms5.S4N0.RA2820.Part19
public import Solution.Catalog.Atoms5.S4N0.RA2820.Part20
public import Solution.Catalog.Atoms5.S4N0.RA2820.Part22
public import Solution.Catalog.Atoms5.S4N0.RA2820.Part23
public import Solution.Catalog.Atoms5.S4N0.RA2820.Part25
public import Solution.Catalog.Atoms5.S4N0.RA2820.Part26
public import Solution.Catalog.Atoms5.S4N0.RA2820.Part27
public import Solution.Catalog.Atoms5.S4N0.RA2820.Part28
public import Solution.Catalog.Atoms5.S4N0.RA2820.Part31
public import Solution.Catalog.Atoms5.S4N0.RA2820.Part33
public import Solution.Catalog.Atoms5.S4N0.RA2820.Part34
public import Solution.Catalog.Atoms5.S4N0.RA2820.Part36
public import Solution.Catalog.Atoms5.S4N0.RA2820.Part38
public import Solution.Catalog.Atoms5.S4N0.RA2820.Part39
public import Solution.Catalog.Atoms5.S4N0.RA2820.Part44
public import Solution.Catalog.Atoms5.S4N0.RA2820.Part52
public import Solution.Catalog.Atoms5.S4N0.RA2820.Part53
public import Solution.Catalog.Atoms5.S4N0.RA2820.Part54
public import Solution.Catalog.Atoms5.S4N0.RA2820.Part55
public import Solution.Catalog.Atoms5.S4N0.RA2820.Part56

/-!
# The refutation of $2820_{3013}$, part 57
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S4N0.RA2820

open Cslib.RelationAlgebra

/-- The lemmas of part 57. -/
def lemmas57 : List CycleCode.ChunkLemma :=
  [⟨7, 0o124434010321410230444104240443041440220344420104113210, 0, 1, 4, 2, [0o00500743102,
    0o10100143275, 0o20000124367], [0, 0, 1, 1, 2, 2]⟩,
   ⟨7, 0o143112010124430410423403240444014240440143440202344420, 0, 1, 2, 3, [0o20000013257,
    0o30100162370, 0o40607521340, 0o50100032071], [0, 1, 2, 0, 3, 3]⟩,
   ⟨7, 0o142314010124430410423402240444034240440143440204344420, 0, 1, 2, 3, [0o20000013257,
    0o40607521340, 0o50100032071], [0, 0, 1, 0, 0, 2]⟩,
   ⟨7, 0o323434030432240240443403340412042440230323120404442340, 0, 1, 3, 1, [0o60003415607,
    0o70200014706, 0o70200061705, 0o101000015607, 0o110003561407, 0o70200016704, 0o120106302175,
    0o130400673250, 0o140200061724, 0o151100430176, 0o160000530167, 0o171000630147,
    0o201100654170, 0o211200056701, 0o140200041726, 0o220400672140, 0o231200413726,
    0o241200012763], [0, 1, 2, 3, 4, 1, 2, 3, 5, 6, 4, 2, 2, 2, 7, 0, 8, 9, 2, 3, 10, 11, 10, 12,
    13, 14, 15, 14, 15, 16, 17, 16, 13]⟩,
   ⟨7, 0o442324040344440430124202410424034240420244240304424230, 0, 1, 2, 2, [0o250100632571,
    0o261000321057, 0o20000132507, 0o270000520367, 0o20000023517], [0, 1, 2, 3, 2, 4]⟩,
   ⟨7, 0o444242040321240430444404240424021440420424240302444230, 0, 1, 2, 2, [0o240400075306,
    0o20000132407, 0o240400072613, 0o20000023417], [0, 0, 1, 2, 3, 0]⟩,
   ⟨7, 0o423244040124340210424303240444024240440434440204434420, 0, 1, 2, 3, [0o40607431250,
    0o210000010267, 0o20000012347, 0o50100032071], [0, 1, 2, 2, 3, 3]⟩,
   ⟨7, 0o443213040324240430442103240431024440430122340403411340, 0, 1, 4, 4, [0o300400372650,
    0o311300657124, 0o210200015723, 0o310300427056, 0o320400675042, 0o211200020756], [0, 1, 2, 3,
    4, 5]⟩,
   ⟨7, 0o144322010312310430423404140444032240440233440202144420, 0, 1, 2, 3, [0o330100204375,
    0o340100402375, 0o350100406375, 0o360100546370, 0o370000643207, 0o401000630247,
    0o50100032071], [0, 0, 0, 1, 1, 2, 3, 4, 5, 4, 6, 6]⟩,
   ⟨7, 0o431443040434220340424301340122044210340424230103232410, 0, 1, 2, 4, [0o410100453670,
    0o300200324716, 0o420100456370, 0o430302617340, 0o441206012734, 0o450200613740], [0, 1, 2, 3,
    4, 5]⟩,
   ⟨7, 0o343422030234410420434103340243044320430244440202113320, 0, 1, 4, 4, [0o460403172560,
    0o470300567123], [0, 1]⟩,
   ⟨7, 0o431332040431410340432101340141031310140342410302111430, 0, 1, 1, 1, [0o501400175634,
    0o511500721356, 0o520300567431, 0o531100215374, 0o70000053247, 0o211200046751, 0o70200061754,
    0o101000014657, 0o310300347651, 0o70000035247, 0o541000316547, 0o551100523476,
    0o560500743165], [0, 1, 2, 3, 4, 4, 5, 6, 7, 8, 9, 9, 10, 11, 5, 0, 12, 6, 7]⟩]

/-- The networks of the lemmas of part 57 are well formed and occur in no representation. -/
theorem dead57 : ∀ p ∈ lemmas57.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunk _
    (auts := auts)
    (prev :=
      [lemmas1.map (fun l => (l.n, l.code)),
       lemmas2.map (fun l => (l.n, l.code)),
       lemmas4.map (fun l => (l.n, l.code)),
       lemmas5.map (fun l => (l.n, l.code)),
       lemmas8.map (fun l => (l.n, l.code)),
       lemmas10.map (fun l => (l.n, l.code)),
       lemmas17.map (fun l => (l.n, l.code)),
       lemmas19.map (fun l => (l.n, l.code)),
       lemmas20.map (fun l => (l.n, l.code)),
       lemmas22.map (fun l => (l.n, l.code)),
       lemmas23.map (fun l => (l.n, l.code)),
       lemmas25.map (fun l => (l.n, l.code)),
       lemmas26.map (fun l => (l.n, l.code)),
       lemmas27.map (fun l => (l.n, l.code)),
       lemmas28.map (fun l => (l.n, l.code)),
       lemmas31.map (fun l => (l.n, l.code)),
       lemmas33.map (fun l => (l.n, l.code)),
       lemmas34.map (fun l => (l.n, l.code)),
       lemmas36.map (fun l => (l.n, l.code)),
       lemmas38.map (fun l => (l.n, l.code)),
       lemmas39.map (fun l => (l.n, l.code)),
       lemmas44.map (fun l => (l.n, l.code)),
       lemmas52.map (fun l => (l.n, l.code)),
       lemmas53.map (fun l => (l.n, l.code)),
       lemmas54.map (fun l => (l.n, l.code)),
       lemmas55.map (fun l => (l.n, l.code)),
       lemmas56.map (fun l => (l.n, l.code))])
    (refs :=
      [(25, 0), (22, 1), (25, 1), (18, 1), (21, 4), (1, 0), (9, 33), (26, 0), (12, 0), (9, 32),
       (24, 3), (15, 2), (23, 0), (8, 2), (0, 14), (8, 13), (6, 3), (2, 0), (11, 13), (4, 0),
       (20, 0), (7, 34), (0, 2), (22, 4), (25, 4), (10, 11), (10, 0), (3, 19), (3, 20), (3, 23),
       (19, 7), (14, 6), (25, 6), (11, 17), (0, 6), (16, 9), (13, 15), (15, 3), (24, 10), (14, 0),
       (5, 12), (17, 5), (5, 6), (11, 0), (8, 22), (18, 7), (22, 5)])
    (imports :=
      [(6, 0o112410010441400140434002440120041310200144220),
       (6, 0o442240040443300440412002440110023110300432130),
       (6, 0o244320020444300440421004440410034240200231120),
       (6, 0o144320010133200410414004340140033110200224420),
       (7, 0o113132010442130140442403440432012440440312340402342440),
       (5, 0o444400040444000440220004420300044230),
       (7, 0o413322040342410130234103420341032330410244440302111130),
       (5, 0o314300030142000110320004430400032240), (5, 0o324100030243000220430004440200013320),
       (7, 0o331423030324410330324101230341044230410244440303111130),
       (7, 0o344323030241330420343404430212031420120233110103342210),
       (6, 0o434340040422300340432004240230032320400432340),
       (5, 0o324200030123000210310004230400023140),
       (6, 0o442130040313200430424002140120013210400324240),
       (6, 0o342320030213200420443002140310033430400223140),
       (6, 0o242310020314300430442002140210034420400132140),
       (6, 0o232140020434400340244002320140014410200444420),
       (5, 0o244300020442000440210004420400032140),
       (6, 0o243240020312300430243003120340022430400433440),
       (6, 0o244430020113200410442004140210043420400322140),
       (5, 0o312100030244000120440002440200014420),
       (7, 0o442423040234120420441202340414044440140211110203224420),
       (6, 0o434410040434100340243004320430044440200113320),
       (6, 0o444410040243100420442004440230043420300112330),
       (6, 0o143210010213400420243003120430023440400143340),
       (6, 0o431340040234200320431001340430034340400421340),
       (6, 0o243420020343200430434003440130043310400224340),
       (6, 0o424120040442100240413004440110012110200213120),
       (6, 0o424130040442100240412004440110012110300312130),
       (6, 0o444130040242100420431004440110012310300311130),
       (6, 0o311210030443400140412001440140023110200142420),
       (6, 0o443220040424300440441003240410024440200231120),
       (6, 0o432410040444100340443002440310044430200113120),
       (6, 0o443230040341200430132003410230021320200322320),
       (6, 0o434230040433200340123004310320023230200323220),
       (7, 0o431124040421330340424101240342011230420234440304312230),
       (7, 0o244312020143320410243404420413033440240133120402243440),
       (6, 0o414330040244100120342004430420034440300312230),
       (7, 0o422333040444220240231402420443034340310321430203243120),
       (6, 0o324430030424300240444004240440044440200334420),
       (6, 0o142430010313200430424002140120043210400324240),
       (6, 0o313320030111200110442003140210031420400222140),
       (6, 0o424340040131300210421004340420031240400431240),
       (6, 0o111320010441300140234001420340031330400234440),
       (6, 0o412420040243100120421002440420043240400211240),
       (6, 0o124240010123200210421004240420023240300421230),
       (6, 0o321320030423400240413001240340033130400243440)])
    (CycleCode.dead_cons dead1 <|
      CycleCode.dead_cons dead2 <|
      CycleCode.dead_cons dead4 <|
      CycleCode.dead_cons dead5 <|
      CycleCode.dead_cons dead8 <|
      CycleCode.dead_cons dead10 <|
      CycleCode.dead_cons dead17 <|
      CycleCode.dead_cons dead19 <|
      CycleCode.dead_cons dead20 <|
      CycleCode.dead_cons dead22 <|
      CycleCode.dead_cons dead23 <|
      CycleCode.dead_cons dead25 <|
      CycleCode.dead_cons dead26 <|
      CycleCode.dead_cons dead27 <|
      CycleCode.dead_cons dead28 <|
      CycleCode.dead_cons dead31 <|
      CycleCode.dead_cons dead33 <|
      CycleCode.dead_cons dead34 <|
      CycleCode.dead_cons dead36 <|
      CycleCode.dead_cons dead38 <|
      CycleCode.dead_cons dead39 <|
      CycleCode.dead_cons dead44 <|
      CycleCode.dead_cons dead52 <|
      CycleCode.dead_cons dead53 <|
      CycleCode.dead_cons dead54 <|
      CycleCode.dead_cons dead55 <|
      CycleCode.dead_cons dead56 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S4N0.RA2820
