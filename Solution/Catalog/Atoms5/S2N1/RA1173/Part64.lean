/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S2N1.RA1173.Base
public import Solution.Catalog.Atoms5.S2N1.RA1173.Part0
public import Solution.Catalog.Atoms5.S2N1.RA1173.Part1
public import Solution.Catalog.Atoms5.S2N1.RA1173.Part2
public import Solution.Catalog.Atoms5.S2N1.RA1173.Part4
public import Solution.Catalog.Atoms5.S2N1.RA1173.Part5
public import Solution.Catalog.Atoms5.S2N1.RA1173.Part6
public import Solution.Catalog.Atoms5.S2N1.RA1173.Part7
public import Solution.Catalog.Atoms5.S2N1.RA1173.Part8
public import Solution.Catalog.Atoms5.S2N1.RA1173.Part11
public import Solution.Catalog.Atoms5.S2N1.RA1173.Part12
public import Solution.Catalog.Atoms5.S2N1.RA1173.Part15
public import Solution.Catalog.Atoms5.S2N1.RA1173.Part16
public import Solution.Catalog.Atoms5.S2N1.RA1173.Part17
public import Solution.Catalog.Atoms5.S2N1.RA1173.Part20
public import Solution.Catalog.Atoms5.S2N1.RA1173.Part21
public import Solution.Catalog.Atoms5.S2N1.RA1173.Part25
public import Solution.Catalog.Atoms5.S2N1.RA1173.Part26
public import Solution.Catalog.Atoms5.S2N1.RA1173.Part29
public import Solution.Catalog.Atoms5.S2N1.RA1173.Part31
public import Solution.Catalog.Atoms5.S2N1.RA1173.Part32
public import Solution.Catalog.Atoms5.S2N1.RA1173.Part36
public import Solution.Catalog.Atoms5.S2N1.RA1173.Part42
public import Solution.Catalog.Atoms5.S2N1.RA1173.Part46
public import Solution.Catalog.Atoms5.S2N1.RA1173.Part47
public import Solution.Catalog.Atoms5.S2N1.RA1173.Part48
public import Solution.Catalog.Atoms5.S2N1.RA1173.Part50
public import Solution.Catalog.Atoms5.S2N1.RA1173.Part52
public import Solution.Catalog.Atoms5.S2N1.RA1173.Part53
public import Solution.Catalog.Atoms5.S2N1.RA1173.Part54
public import Solution.Catalog.Atoms5.S2N1.RA1173.Part55
public import Solution.Catalog.Atoms5.S2N1.RA1173.Part56
public import Solution.Catalog.Atoms5.S2N1.RA1173.Part57
public import Solution.Catalog.Atoms5.S2N1.RA1173.Part58
public import Solution.Catalog.Atoms5.S2N1.RA1173.Part59
public import Solution.Catalog.Atoms5.S2N1.RA1173.Part60
public import Solution.Catalog.Atoms5.S2N1.RA1173.Part61

/-!
# The refutation of $1173_{1316}$, part 64
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S2N1.RA1173

open Cslib.RelationAlgebra

/-- The lemmas of part 64. -/
def lemmas64 : List CycleCode.ChunkLemma :=
  [⟨6, 0o444310030334400340413003430420043130400134230, 0, 1, 2, 1, [0o00000304516,
    0o10200043651, 0o21000501436, 0o30200013604, 0o41300406513, 0o50300006152], [0, 1, 2, 3, 3, 3,
    4, 5, 0, 5, 2, 3, 5, 3]⟩,
   ⟨6, 0o133440010321100440341004240310031340300311140, 0, 1, 1, 2, [0o60300516234,
    0o70300516234, 0o100200502613, 0o30200002615], [0, 1, 2, 3]⟩,
   ⟨6, 0o341440040344100340431001330410033430300311140, 0, 1, 1, 2, [0o110200215630,
    0o121400164350, 0o130300136450, 0o140000025136], [0, 1, 2, 3]⟩,
   ⟨6, 0o414430030413400130143003110430034330300434440, 0, 1, 2, 2, [0o110200315642,
    0o151300256341], [0, 1]⟩,
   ⟨6, 0o341310040314400340234001120220043420300133240, 0, 1, 3, 2, [0o61000432106,
    0o161300026543, 0o171000302546, 0o50300006345], [0, 0, 0, 1, 2, 3]⟩,
   ⟨6, 0o443440030344100340231004320410033430400311130, 0, 1, 4, 4, [0o200300006314,
    0o11400064310, 0o11300046013, 0o50300006254, 0o211500602314, 0o200300006452, 0o221500602314,
    0o231500602354, 0o240100034061, 0o50100003061, 0o50300006425, 0o50100004065, 0o251300056324,
    0o11400062450, 0o261000420316, 0o50300006542, 0o250300046325, 0o11300026054, 0o270500613450,
    0o300300206415, 0o310000120456, 0o240100042065, 0o320100104362], [0, 0, 0, 1, 1, 1, 2, 3, 2,
    4, 5, 4, 6, 6, 7, 8, 3, 8, 9, 9, 9, 9, 9, 9, 9, 3, 9, 0, 0, 10, 1, 1, 1, 2, 11, 2, 12, 13, 14,
    11, 9, 9, 9, 9, 9, 9, 9, 9, 9, 0, 0, 0, 15, 1, 1, 2, 11, 2, 16, 17, 18, 11, 19, 17, 20, 15,
    21, 22, 8, 11, 8]⟩,
   ⟨6, 0o341330040114100310243001120220043320400414230, 0, 1, 4, 2, [0o60000532106,
    0o331000302456, 0o250100052164], [0, 1, 0, 2]⟩,
   ⟨6, 0o341140040241300320134001310410011430300343140, 0, 1, 2, 2, [0o250200051604,
    0o340200401653, 0o350400265401, 0o360200351604, 0o371200351640], [0, 1, 2, 3, 0, 4, 0]⟩,
   ⟨6, 0o434130030142400410441003330410012330300431140, 0, 1, 1, 2, [0o400400362054,
    0o351000310546, 0o411000413056, 0o10300046350, 0o420500614035, 0o50300006054, 0o10400064053],
    [0, 1, 2, 1, 2, 3, 4, 5, 6]⟩,
   ⟨6, 0o411330030131400110434001430210041420400433130, 0, 1, 2, 2, [0o431300416502,
    0o441300416502, 0o151300316450, 0o351400265403, 0o450200401635, 0o251200053604], [0, 1, 2, 3,
    4, 5]⟩,
   ⟨6, 0o444130030414300330114003110410013130300443140, 0, 1, 2, 2, [0o461200215603,
    0o470200514603, 0o500200513604, 0o350400263501, 0o250200031605], [0, 1, 2, 3, 4]⟩,
   ⟨6, 0o142430010443100330134002310310034440400413130, 0, 1, 2, 2, [0o60300306512,
    0o510200305621, 0o70300306512], [0, 1, 0, 2]⟩,
   ⟨7, 0o342441040232340320234102420213032420420343130401314230, 0, 1, 4, 4, [0o10000005617,
    0o11000015307, 0o50300007350, 0o50300007615, 0o240400071350, 0o251400073451, 0o520300017562,
    0o240300007615, 0o50100006075, 0o50000003157, 0o530500705416, 0o540500705416, 0o550500705416,
    0o560500705416, 0o570501745203, 0o250000013207, 0o600100542071], [0, 1, 1, 2, 2, 2, 3, 4, 4,
    0, 1, 1, 3, 5, 5, 0, 1, 1, 2, 2, 2, 0, 6, 7, 8, 3, 9, 0, 6, 7, 8, 0, 10, 7, 11, 3, 12, 0, 13,
    3, 14, 15, 15, 15, 3, 15, 15, 15, 15, 15, 15, 15, 3, 5, 5, 15, 15, 15, 15, 15, 0, 10, 3, 12,
    0, 13, 3, 16]⟩,
   ⟨7, 0o113143010242430120241204320133012310320331440304424240, 0, 1, 3, 3, [0o520200015706,
    0o610500764512, 0o620400674021, 0o630405674012, 0o50000006517, 0o640607645012, 0o651500764512,
    0o50100006570, 0o660400573612, 0o670506740251, 0o700300047612, 0o710400674205, 0o720006502417,
    0o730400573612, 0o50300007361, 0o740400673012, 0o750200125706, 0o31300067201, 0o761400674021,
    0o771500753612, 0o1000300217536, 0o1011100352671, 0o1021000125637, 0o1030100635271,
    0o240400075613], [0, 1, 2, 3, 4, 2, 5, 6, 7, 4, 8, 9, 7, 0, 10, 11, 12, 4, 8, 1, 2, 4, 13, 6,
    7, 4, 13, 9, 7, 0, 14, 15, 16, 4, 15, 0, 14, 15, 17, 14, 15, 17, 16, 4, 15, 0, 18, 19, 16, 4,
    20, 17, 4, 20, 0, 21, 19, 17, 16, 4, 20, 18, 22, 4, 23, 24, 4, 23]⟩]

/-- The networks of the lemmas of part 64 are well formed and occur in no representation. -/
theorem dead64 : ∀ p ∈ lemmas64.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunk _
    (auts := auts)
    (prev :=
      [lemmas0.map (fun l => (l.n, l.code)),
       lemmas1.map (fun l => (l.n, l.code)),
       lemmas2.map (fun l => (l.n, l.code)),
       lemmas4.map (fun l => (l.n, l.code)),
       lemmas5.map (fun l => (l.n, l.code)),
       lemmas6.map (fun l => (l.n, l.code)),
       lemmas7.map (fun l => (l.n, l.code)),
       lemmas8.map (fun l => (l.n, l.code)),
       lemmas11.map (fun l => (l.n, l.code)),
       lemmas12.map (fun l => (l.n, l.code)),
       lemmas15.map (fun l => (l.n, l.code)),
       lemmas16.map (fun l => (l.n, l.code)),
       lemmas17.map (fun l => (l.n, l.code)),
       lemmas20.map (fun l => (l.n, l.code)),
       lemmas21.map (fun l => (l.n, l.code)),
       lemmas25.map (fun l => (l.n, l.code)),
       lemmas26.map (fun l => (l.n, l.code)),
       lemmas29.map (fun l => (l.n, l.code)),
       lemmas31.map (fun l => (l.n, l.code)),
       lemmas32.map (fun l => (l.n, l.code)),
       lemmas36.map (fun l => (l.n, l.code)),
       lemmas42.map (fun l => (l.n, l.code)),
       lemmas46.map (fun l => (l.n, l.code)),
       lemmas47.map (fun l => (l.n, l.code)),
       lemmas48.map (fun l => (l.n, l.code)),
       lemmas50.map (fun l => (l.n, l.code)),
       lemmas52.map (fun l => (l.n, l.code)),
       lemmas53.map (fun l => (l.n, l.code)),
       lemmas54.map (fun l => (l.n, l.code)),
       lemmas55.map (fun l => (l.n, l.code)),
       lemmas56.map (fun l => (l.n, l.code)),
       lemmas57.map (fun l => (l.n, l.code)),
       lemmas58.map (fun l => (l.n, l.code)),
       lemmas59.map (fun l => (l.n, l.code)),
       lemmas60.map (fun l => (l.n, l.code)),
       lemmas61.map (fun l => (l.n, l.code))])
    (refs :=
      [(9, 0), (8, 4), (10, 45), (29, 20), (34, 46), (13, 0), (35, 0), (33, 15), (9, 22), (35, 1),
       (7, 19), (21, 27), (30, 0), (25, 34), (25, 30), (24, 41), (8, 5), (4, 25), (4, 26),
       (2, 29), (14, 19), (3, 0), (20, 28), (35, 3), (33, 23), (31, 4), (10, 40), (22, 18),
       (4, 30), (35, 5), (0, 33), (0, 15), (7, 47), (30, 40), (28, 23), (8, 39), (8, 38), (35, 2),
       (27, 16), (18, 22), (23, 28), (16, 9), (34, 29), (5, 5), (5, 7), (5, 6), (12, 4), (35, 11),
       (1, 20), (6, 0), (19, 41), (19, 8), (19, 7), (7, 3), (26, 15), (35, 7), (32, 28), (15, 14),
       (20, 25), (10, 37), (11, 11), (17, 34), (5, 45), (10, 34), (10, 38), (12, 29), (11, 14),
       (8, 7)])
    (imports :=
      [(6, 0o343140040313200340341004140310014340100321110),
       (5, 0o313400040431000130410004430300031140),
       (6, 0o143330010443200330411004330410044130300421140),
       (5, 0o114300010434000130240003420300043340),
       (6, 0o314340040214300120112003110430043130100342410), (4, 0o143000010430000330400004430),
       (6, 0o413310030243100120223004320420044230400114230),
       (6, 0o423310030243100220223004320420044230400114230),
       (6, 0o431430030114100410434001130240033420300413340),
       (6, 0o412310030324300140144002210210043320100143110),
       (6, 0o243440020341100340431004330410031430300311140),
       (6, 0o423330030443100230421004330410044230400411130),
       (5, 0o143300010443000330420004330400044230),
       (6, 0o421130030213300220112001110430014130400442430),
       (6, 0o241440020311200340131001110430031430400321430),
       (6, 0o324310040214400220113003110420043130400134230),
       (5, 0o413100030141000110340004340300011340),
       (6, 0o413310030114100110234004120430043430400113430),
       (6, 0o413330030114100110234004120430043430400413430),
       (6, 0o413430030114100110234004120430033430300413440),
       (5, 0o413300030144000110430004330400043430), (5, 0o134300010231000420230003420400041430),
       (6, 0o314330040123400110143003210420044330400434230),
       (6, 0o423130030433400230431004430310014440400431130),
       (6, 0o143440010413300330141004110430034330300341440),
       (6, 0o343330040134400310134004410310043440400433130),
       (6, 0o434330030114100410334003140320043440300413240),
       (6, 0o421410030213300220114001110320034140300143240),
       (6, 0o311420040423300130214001220110034110400243130),
       (6, 0o313140040412200130341004140310012340400321130),
       (6, 0o331420040114300410231001120230033420400241430),
       (6, 0o442230030114300310214002120420023130400443230),
       (6, 0o241410020211400320133001110430031430400134430),
       (6, 0o213440020441200130134004310310031440400323130),
       (6, 0o231410020233100420413001430140034110400114330),
       (6, 0o144340010233200320423003430410044230100324110),
       (6, 0o144340010233200320424003430410044230100323110),
       (6, 0o413130030323400140244004220210014320100433110),
       (6, 0o344110040124100310143003210210013320400114130),
       (6, 0o144340010323100340134003210210044420300313140),
       (6, 0o141340010123300310143001210220044320400344230),
       (6, 0o431130030421300430124001210320011240300443240),
       (5, 0o343300040131000310420004430400041230),
       (6, 0o311440040313100140234001120430034430300313440),
       (6, 0o341440040313100340234001120430034430300313440),
       (6, 0o331440040313100440234001120430034430300313440),
       (6, 0o314440040313100140234003120430034430300313440),
       (7, 0o334341040431330430231203420243041420220341320401424230),
       (6, 0o224430020313400240234003120430034430400433430),
       (6, 0o411310030114100110214001120420043130400113230),
       (6, 0o413140030141300110241004320240011320300341340),
       (7, 0o132342010213410420143102110214044320420334130402113230),
       (7, 0o213431020113410110221404120342034240420431330401132230),
       (6, 0o314410040113100110213003120320034140300114240),
       (6, 0o341420040433100330431001430410034430400211130),
       (7, 0o313114040241330120242104320244011320230142320403413430),
       (5, 0o411400030431000130410001430400031130),
       (6, 0o411310030314100140422001130220043220400112230),
       (7, 0o131142010322430440224301220331012240140333410402441330),
       (6, 0o341420040333100340431001430410034430400211130),
       (6, 0o433410030143300410331004340420034430400141230),
       (6, 0o434330030242100420331003340420042430400411230),
       (6, 0o414130030134400110231003420230013420400431430),
       (6, 0o134440010313200440341003140310034340300321140),
       (6, 0o342110040434300330443002430410013330400144130),
       (6, 0o413440030211300120134004110430031430400343430),
       (6, 0o344330040211300320131003110430041430300441440),
       (6, 0o311440040314300140234001120430033430300343440)])
    (CycleCode.dead_cons dead0 <|
      CycleCode.dead_cons dead1 <|
      CycleCode.dead_cons dead2 <|
      CycleCode.dead_cons dead4 <|
      CycleCode.dead_cons dead5 <|
      CycleCode.dead_cons dead6 <|
      CycleCode.dead_cons dead7 <|
      CycleCode.dead_cons dead8 <|
      CycleCode.dead_cons dead11 <|
      CycleCode.dead_cons dead12 <|
      CycleCode.dead_cons dead15 <|
      CycleCode.dead_cons dead16 <|
      CycleCode.dead_cons dead17 <|
      CycleCode.dead_cons dead20 <|
      CycleCode.dead_cons dead21 <|
      CycleCode.dead_cons dead25 <|
      CycleCode.dead_cons dead26 <|
      CycleCode.dead_cons dead29 <|
      CycleCode.dead_cons dead31 <|
      CycleCode.dead_cons dead32 <|
      CycleCode.dead_cons dead36 <|
      CycleCode.dead_cons dead42 <|
      CycleCode.dead_cons dead46 <|
      CycleCode.dead_cons dead47 <|
      CycleCode.dead_cons dead48 <|
      CycleCode.dead_cons dead50 <|
      CycleCode.dead_cons dead52 <|
      CycleCode.dead_cons dead53 <|
      CycleCode.dead_cons dead54 <|
      CycleCode.dead_cons dead55 <|
      CycleCode.dead_cons dead56 <|
      CycleCode.dead_cons dead57 <|
      CycleCode.dead_cons dead58 <|
      CycleCode.dead_cons dead59 <|
      CycleCode.dead_cons dead60 <|
      CycleCode.dead_cons dead61 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S2N1.RA1173
