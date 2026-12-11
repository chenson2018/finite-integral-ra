/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S4N0.RA1891.Base
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part90
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part298
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part388
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part414
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part532
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part613
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part709
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1110
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1123
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1157
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1180
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1310
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1390
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1436
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1474
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1476
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1481
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1619
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1728
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1768
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1787
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1811
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1816
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1824
public import Solution.Theory.Chunks9

/-!
# The refutation of $1891_{3013}$, part 1825
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S4N0.RA1891

open Cslib.RelationAlgebra

/-- The lemmas of part 1825. -/
def lemmas1825 : List CycleCode.ChunkLemma :=
  [⟨8, 0o434143240112342310331424130433112340343431330123443410122213210, 0, 1, 4, 4,
    [0x01618542703, 0x10782514730, 0x20783014725, 0x30437084152, 0x41514872503, 0x51331748052,
    0x60782471530, 0x71638752140, 0x81134761085, 0x91447182530, 0xa1302418637], [0, 1, 1, 2, 3, 4,
    5, 6, 7, 8, 9, 9, 10]⟩,
   ⟨8, 0o134421310134244310313124330124344110133223210221414320134233210, 0, 1, 4, 2,
    [0xb0303418607, 0xc0570814623, 0xa1103047186, 0xd1784061732], [0, 0, 1, 2, 0, 3]⟩,
   ⟨8, 0o321444430241443220224221420411341240233444120214421320143233110, 0, 1, 4, 2,
    [0xe0104301687, 0xb0303618704, 0xa1103064187, 0xf0441387650, 0x100787634150], [0, 0, 1, 2, 1,
    2, 3, 4, 0, 0, 1, 2, 1, 2, 3, 4, 0, 1, 2, 3]⟩,
   ⟨8, 0o134334110114334310341414130343434430413331440434343140314143330, 0, 1, 4, 4,
    [0x110024703168, 0x121504831607, 0x131413782064, 0x141217463805, 0x150235017846,
    0x160237105846, 0x170272314865, 0xa0201234876, 0x181241632870, 0x190648027631, 0x1a0426487013,
    0x1b1341268370, 0x1c0404287631], [0, 1, 2, 0, 1, 3, 4, 5, 6, 7, 8, 9, 8, 10, 11, 12]⟩,
   ⟨8, 0o431443340331144330413441340143141110243413420433443440134413310, 0, 1, 2, 3,
    [0x1d0242653810, 0x120507862410, 0xa1202567804], [0, 1, 2]⟩,
   ⟨8, 0o343414330314141430432133140143444310334112430434413340331344330, 0, 1, 4, 4,
    [0x110073605148, 0x121503851406, 0x131415687043, 0x1e0572801534, 0xa0201753864], [0, 1, 2, 3,
    4]⟩,
   ⟨8, 0o434143340313344330344444130414313440131434110333444330134431310, 0, 1, 2, 3,
    [0x120507864310, 0xa1204567803], [0, 1, 0]⟩]

/-- The networks of the lemmas of part 1825 are well formed and occur in no representation. -/
theorem dead1825 : ∀ p ∈ lemmas1825.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunkW _
    (auts := auts)
    (prev :=
      [lemmas90.map (fun l => (l.n, l.code)),
       lemmas298.map (fun l => (l.n, l.code)),
       lemmas388.map (fun l => (l.n, l.code)),
       lemmas414.map (fun l => (l.n, l.code)),
       lemmas532.map (fun l => (l.n, l.code)),
       lemmas613.map (fun l => (l.n, l.code)),
       lemmas709.map (fun l => (l.n, l.code)),
       lemmas1110.map (fun l => (l.n, l.code)),
       lemmas1123.map (fun l => (l.n, l.code)),
       lemmas1157.map (fun l => (l.n, l.code)),
       lemmas1180.map (fun l => (l.n, l.code)),
       lemmas1310.map (fun l => (l.n, l.code)),
       lemmas1390.map (fun l => (l.n, l.code)),
       lemmas1436.map (fun l => (l.n, l.code)),
       lemmas1474.map (fun l => (l.n, l.code)),
       lemmas1476.map (fun l => (l.n, l.code)),
       lemmas1481.map (fun l => (l.n, l.code)),
       lemmas1619.map (fun l => (l.n, l.code)),
       lemmas1728.map (fun l => (l.n, l.code)),
       lemmas1768.map (fun l => (l.n, l.code)),
       lemmas1787.map (fun l => (l.n, l.code)),
       lemmas1811.map (fun l => (l.n, l.code)),
       lemmas1816.map (fun l => (l.n, l.code)),
       lemmas1824.map (fun l => (l.n, l.code))])
    (refs :=
      [(21, 13), (21, 0), (8, 13), (8, 14), (12, 26), (8, 15), (3, 31), (6, 22), (8, 16), (21, 1),
       (23, 0), (19, 0), (17, 10), (17, 11), (22, 0), (0, 9), (0, 10), (20, 3), (11, 23), (15, 7),
       (13, 6), (2, 10), (1, 1), (4, 17), (16, 23), (5, 6), (7, 27), (14, 24), (9, 15), (10, 1),
       (18, 4)])
    (imports :=
      [(8, 0o334141330211134320414244140431311140324414330211321220434434140),
       (8, 0o124313410113432210433324140334133330441143340123334410342211230),
       (8, 0o144142110344133430112224410331414130433412340432321340113243310),
       (8, 0o131443310244334320411221440341244130333431430413321340134223110),
       (8, 0o434131340134413310121344310342114230124341410241132220433414440),
       (8, 0o313444430443131140332433430114443310312412130224344120141342210),
       (8, 0o211423420341132130433411440331241330441213340323341430342121230),
       (8, 0o414433440112343110434324140134242310142334310413434440143222110),
       (8, 0o312344430314144130342342130322134430133412210324432330144413210),
       (8, 0o344443130413412440313314130224343120142443210423134440412132240),
       (7, 0o413443040441330140333403430141041310230433420103341310),
       (7, 0o133434010413340340241103120143043410410331440304413130),
       (8, 0o341412430413423440211131120442343140321141430242212220143331410),
       (8, 0o131234310443312340314421430313223130142334110324143430132222210),
       (7, 0o431431040331140330134401310424041340430314240101444310),
       (8, 0o144142310324421430341234230111414410324441130232221220231344320),
       (8, 0o113422410341424130144233410432341440123244310212222220244333120),
       (8, 0o433443140443311340134113410334443330141434310343114430311141430),
       (7, 0o144133010134320410134404310443014340310334430103243110),
       (8, 0o133344410413434340441133140134133410443441340334314430144313310),
       (8, 0o344134330314414430144344110313114430143344110324133430134413210),
       (8, 0o431313440143231310314441430443333140141124410333343430141431310),
       (8, 0o313413430413341140344333130144443410231134420333434330141341310),
       (8, 0o334411330444131340133444410343444330113113410331343130131443310),
       (8, 0o414313340413334140344134130334433430144134310133314410134344310),
       (8, 0o144413310413344440314334130334443130134134310433434340134344310),
       (8, 0o341334430111434410344331130344431430143344410334334430144343310),
       (8, 0o431443340343134330413441440431343140313413330443341140134433410),
       (8, 0o434143340434133340133444310334414330134413310433344340133444310),
       (8, 0o434143140132143310314444330114412110343414130323444430113443210),
       (8, 0o113444310334234130443133340334444430133423310344314330134343410)])
    (CycleCode.dead_cons dead90 <|
      CycleCode.dead_cons dead298 <|
      CycleCode.dead_cons dead388 <|
      CycleCode.dead_cons dead414 <|
      CycleCode.dead_cons dead532 <|
      CycleCode.dead_cons dead613 <|
      CycleCode.dead_cons dead709 <|
      CycleCode.dead_cons dead1110 <|
      CycleCode.dead_cons dead1123 <|
      CycleCode.dead_cons dead1157 <|
      CycleCode.dead_cons dead1180 <|
      CycleCode.dead_cons dead1310 <|
      CycleCode.dead_cons dead1390 <|
      CycleCode.dead_cons dead1436 <|
      CycleCode.dead_cons dead1474 <|
      CycleCode.dead_cons dead1476 <|
      CycleCode.dead_cons dead1481 <|
      CycleCode.dead_cons dead1619 <|
      CycleCode.dead_cons dead1728 <|
      CycleCode.dead_cons dead1768 <|
      CycleCode.dead_cons dead1787 <|
      CycleCode.dead_cons dead1811 <|
      CycleCode.dead_cons dead1816 <|
      CycleCode.dead_cons dead1824 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S4N0.RA1891
