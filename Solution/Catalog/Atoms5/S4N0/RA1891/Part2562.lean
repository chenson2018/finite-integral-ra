/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S4N0.RA1891.Base
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part244
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part599
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part960
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part963
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part965
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part985
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1013
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1046
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1087
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1190
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1219
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1266
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1277
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1549
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1851
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1865
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1891
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1920
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1942
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1943
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1950
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1957
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1958
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1959
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2147
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2196
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2220
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2241
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2256
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2271
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2274
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2276
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2282
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2313
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2325
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2344
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2366
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2378
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2398
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2404
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2427
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2428
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2441
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2455
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2462
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2464
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2465
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2475
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2493
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2498
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2499
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2502
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2505
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2510
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2515
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2517
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2520
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2522
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2529
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2537
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2538
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2540
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2543
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2545
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2557
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2558
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2560
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2561
public import Solution.Theory.Chunks9

/-!
# The refutation of $1891_{3013}$, part 2562
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S4N0.RA1891

open Cslib.RelationAlgebra

/-- The lemmas of part 2562. -/
def lemmas2562 : List CycleCode.ChunkLemma :=
  [⟨7, 0o314443030433440140343104330114043410330443130103414310, 0, 1, 2, 3, [0x01512730564,
    0x10300157364, 0x20772630154, 0x11300357146, 0x30300027364, 0x41452170346, 0x51776254031,
    0x60235120746], [0, 1, 2, 3, 4, 5, 6, 7, 3]⟩,
   ⟨8, 0o431443340113334310234211120142443310114434410433322140134144310, 0, 1, 4, 4,
    [0x71156471082, 0x81136520187, 0x90076405128, 0xa0400086210, 0xb0101352687], [0, 1, 2, 3, 4,
    3, 3, 3, 3, 3]⟩,
   ⟨8, 0o444333440313441430343134130441233440114343410213411120341324130, 0, 1, 1, 1,
    [0xc1026704358, 0xd0784257361, 0xe1787346250, 0xf0357238416, 0x101456081732, 0x111572835046,
    0x120062354078, 0x131300238764, 0x140114603287, 0x151031062578, 0x160143267185], [0, 1, 2, 3,
    4, 5, 6, 7, 8, 9, 10]⟩,
   ⟨8, 0o344413330314141430311414130334344130434111340323444330131134210, 0, 1, 4, 4,
    [0x30100006183, 0xa0400083410, 0x170127036184, 0x180051046378, 0x190031574608, 0x1a0031654078,
    0x1b0074516038, 0x1c0163174085, 0x1d1376148053, 0x1e0153012784], [0, 1, 0, 2, 1, 0, 0, 1, 1,
    3, 4, 5, 0, 0, 6, 7, 8, 9]⟩,
   ⟨8, 0o133344410141131310444433440111331410334414130234341320141334310, 0, 1, 3, 3,
    [0xa1400085310, 0x1f1135240187, 0x201052730148, 0x210252730814, 0x220782375410,
    0x231030451278, 0x241041032578, 0x250784237510, 0x261103524187], [0, 0, 0, 0, 1, 2, 1, 2, 0,
    0, 0, 3, 4, 3, 4, 5, 6, 7, 0, 0, 8, 8, 0, 0]⟩,
   ⟨8, 0o213143420221112120444333240234411420244414320413134440142344110, 0, 1, 4, 2,
    [0x271454781602, 0x280570851426, 0x290164571082, 0x2a1043057218, 0x2b0514825760,
    0x2c0554861720, 0x2d0648015726, 0x2e0154760182, 0x2f1465781402, 0x301012057648,
    0x311554876120, 0x320167521084, 0x331454786120, 0x340785471602, 0x30400084520, 0x350314758062,
    0x360785470126], [0, 1, 2, 3, 4, 5, 6, 7, 0, 1, 2, 5, 6, 7, 8, 9, 10, 11, 12, 8, 9, 13, 10,
    11, 14, 14, 14, 15, 16, 14, 14, 14, 14, 14]⟩,
   ⟨8, 0o443343440131343410341313330144431410341431430323434430143141210, 0, 1, 3, 3,
    [0x220782647501, 0x241050162748, 0x250785264701, 0xa1400086710, 0x231061570248, 0x31100036482,
    0xa1100034087, 0x1f1167251084, 0x370100061387, 0x201072461058, 0x380200064837], [0, 1, 2, 3,
    4, 3, 5, 6, 6, 3, 7, 8, 3, 9, 10, 3, 6]⟩,
   ⟨8, 0o434443340333343330144424310124143410234434220143444310133214410, 0, 1, 4, 4,
    [0xa0400083610, 0x1f0136541087, 0x200065731048, 0x260113654087, 0x211265731804,
    0x221785376401, 0x230031460578, 0x251784537601, 0x240040135678], [0, 0, 1, 2, 0, 3, 0, 0, 0,
    0, 0, 4, 5, 6, 7, 8, 0, 0, 1, 2, 0, 3, 0, 0, 0, 4, 5, 6, 8, 0, 0, 0, 0, 0, 4, 5, 6, 7, 8]⟩,
   ⟨8, 0o341232430443423440143131410332423430124343310242212220143344410, 0, 1, 3, 3,
    [0x391101427386, 0x3a0160451782], [0, 1]⟩,
   ⟨8, 0o113244110431342140334343330244321320121434410334434230112431310, 0, 1, 4, 4,
    [0xa0400085410, 0x211246251807, 0x230051740628, 0x1f0154671082, 0x260115467082,
    0x251787652401, 0x221786524701, 0x240070156428, 0x3b0130126485], [0, 0, 0, 0, 1, 2, 3, 4, 0,
    0, 1, 0, 0, 0, 5, 0, 0, 6, 7, 8, 0, 6]⟩,
   ⟨8, 0o132343410133413310144232310113133410344444130433123440143314310, 0, 1, 3, 3,
    [0xa1400082710, 0x210225370816, 0x3c0500832416, 0x220785732610, 0x241061075238,
    0x250786573210, 0x1f1172560183, 0x261107256183, 0x201025370168], [0, 1, 0, 0, 2, 0, 0, 3, 0,
    4, 0, 5, 0, 6, 7, 8]⟩,
   ⟨8, 0o334334430442111340341114430441332440113311410344111130341133430, 0, 1, 4, 1,
    [0x3d0371548206, 0x3e1784731250, 0x3f1337428105, 0x401786534710, 0x411523815740,
    0x420618273405, 0x430648173250, 0x440473182450, 0x450414382750, 0x460040153678,
    0x470060145278, 0x480125104687, 0x490782437150, 0x4a0102064587], [0, 1, 2, 3, 4, 5, 6, 7, 8,
    3, 9, 10, 11, 12, 3, 9, 13]⟩,
   ⟨8, 0o443343340141333410341333430134431410341431330413334440233341120, 0, 1, 2, 3,
    [0x4b1780417532, 0x4c0787153240, 0x4d1325178634, 0x4e0005213478, 0x4f1164215387,
    0x171787516243], [0, 0, 1, 2, 3, 3, 4, 5]⟩,
   ⟨8, 0o412314340141331110123442410134331210344133330444344440331434430, 0, 1, 4, 3,
    [0x500203162874, 0x510783417206, 0x521001065428, 0x531343178206, 0x541472481306,
    0x521001063428, 0x551783714260, 0x560551827406], [0, 0, 1, 2, 3, 4, 5, 6, 5, 7]⟩,
   ⟨8, 0o134342410413114340444334140324333430134414210412134340144334110, 0, 1, 4, 4,
    [0x1f0143760185, 0x260104376185, 0x200037540168, 0xa0400083410, 0x211237540816,
    0x571047213058, 0x221787453610, 0x240061047358, 0x230040631758, 0x251786745310], [0, 1, 2, 3,
    3, 3, 3, 3, 3, 4, 5, 6, 7, 0, 1, 2, 3, 3, 3, 3, 3, 4, 8, 9, 6, 7, 0, 2]⟩]

/-- The networks of the lemmas of part 2562 are well formed and occur in no representation. -/
theorem dead2562 : ∀ p ∈ lemmas2562.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunkW _
    (auts := auts)
    (prev :=
      [lemmas244.map (fun l => (l.n, l.code)),
       lemmas599.map (fun l => (l.n, l.code)),
       lemmas960.map (fun l => (l.n, l.code)),
       lemmas963.map (fun l => (l.n, l.code)),
       lemmas965.map (fun l => (l.n, l.code)),
       lemmas985.map (fun l => (l.n, l.code)),
       lemmas1013.map (fun l => (l.n, l.code)),
       lemmas1046.map (fun l => (l.n, l.code)),
       lemmas1087.map (fun l => (l.n, l.code)),
       lemmas1190.map (fun l => (l.n, l.code)),
       lemmas1219.map (fun l => (l.n, l.code)),
       lemmas1266.map (fun l => (l.n, l.code)),
       lemmas1277.map (fun l => (l.n, l.code)),
       lemmas1549.map (fun l => (l.n, l.code)),
       lemmas1851.map (fun l => (l.n, l.code)),
       lemmas1865.map (fun l => (l.n, l.code)),
       lemmas1891.map (fun l => (l.n, l.code)),
       lemmas1920.map (fun l => (l.n, l.code)),
       lemmas1942.map (fun l => (l.n, l.code)),
       lemmas1943.map (fun l => (l.n, l.code)),
       lemmas1950.map (fun l => (l.n, l.code)),
       lemmas1957.map (fun l => (l.n, l.code)),
       lemmas1958.map (fun l => (l.n, l.code)),
       lemmas1959.map (fun l => (l.n, l.code)),
       lemmas2147.map (fun l => (l.n, l.code)),
       lemmas2196.map (fun l => (l.n, l.code)),
       lemmas2220.map (fun l => (l.n, l.code)),
       lemmas2241.map (fun l => (l.n, l.code)),
       lemmas2256.map (fun l => (l.n, l.code)),
       lemmas2271.map (fun l => (l.n, l.code)),
       lemmas2274.map (fun l => (l.n, l.code)),
       lemmas2276.map (fun l => (l.n, l.code)),
       lemmas2282.map (fun l => (l.n, l.code)),
       lemmas2313.map (fun l => (l.n, l.code)),
       lemmas2325.map (fun l => (l.n, l.code)),
       lemmas2344.map (fun l => (l.n, l.code)),
       lemmas2366.map (fun l => (l.n, l.code)),
       lemmas2378.map (fun l => (l.n, l.code)),
       lemmas2398.map (fun l => (l.n, l.code)),
       lemmas2404.map (fun l => (l.n, l.code)),
       lemmas2427.map (fun l => (l.n, l.code)),
       lemmas2428.map (fun l => (l.n, l.code)),
       lemmas2441.map (fun l => (l.n, l.code)),
       lemmas2455.map (fun l => (l.n, l.code)),
       lemmas2462.map (fun l => (l.n, l.code)),
       lemmas2464.map (fun l => (l.n, l.code)),
       lemmas2465.map (fun l => (l.n, l.code)),
       lemmas2475.map (fun l => (l.n, l.code)),
       lemmas2493.map (fun l => (l.n, l.code)),
       lemmas2498.map (fun l => (l.n, l.code)),
       lemmas2499.map (fun l => (l.n, l.code)),
       lemmas2502.map (fun l => (l.n, l.code)),
       lemmas2505.map (fun l => (l.n, l.code)),
       lemmas2510.map (fun l => (l.n, l.code)),
       lemmas2515.map (fun l => (l.n, l.code)),
       lemmas2517.map (fun l => (l.n, l.code)),
       lemmas2520.map (fun l => (l.n, l.code)),
       lemmas2522.map (fun l => (l.n, l.code)),
       lemmas2529.map (fun l => (l.n, l.code)),
       lemmas2537.map (fun l => (l.n, l.code)),
       lemmas2538.map (fun l => (l.n, l.code)),
       lemmas2540.map (fun l => (l.n, l.code)),
       lemmas2543.map (fun l => (l.n, l.code)),
       lemmas2545.map (fun l => (l.n, l.code)),
       lemmas2557.map (fun l => (l.n, l.code)),
       lemmas2558.map (fun l => (l.n, l.code)),
       lemmas2560.map (fun l => (l.n, l.code)),
       lemmas2561.map (fun l => (l.n, l.code))])
    (refs :=
      [(67, 0), (61, 0), (44, 1), (16, 5), (57, 12), (63, 3), (57, 13), (67, 1), (18, 9),
       (40, 18), (49, 0), (1, 23), (32, 2), (47, 6), (52, 4), (15, 10), (53, 0), (42, 31),
       (29, 19), (6, 16), (2, 6), (48, 8), (67, 4), (22, 1), (17, 14), (62, 18), (9, 21), (45, 2),
       (67, 3), (26, 10), (25, 4), (23, 25), (66, 5), (36, 21), (67, 7), (7, 1), (13, 11),
       (38, 28), (18, 13), (60, 15), (30, 20), (18, 21), (67, 9), (20, 27), (24, 26), (31, 16),
       (28, 2), (21, 25), (4, 29), (35, 0), (4, 30), (14, 9), (27, 20), (12, 25), (10, 10),
       (59, 0), (54, 0), (0, 9), (67, 13), (8, 12), (58, 0), (51, 4), (50, 8), (60, 12), (43, 17),
       (39, 23), (67, 6), (67, 11), (50, 9), (60, 13), (55, 3), (3, 26), (3, 27), (60, 14),
       (37, 19), (67, 15), (56, 5), (51, 5), (5, 4), (34, 4), (33, 21), (67, 16), (41, 13),
       (64, 10), (11, 31), (46, 6), (65, 27), (19, 8)])
    (imports :=
      [(8, 0o441133440114433410221121120343414230341341430433313440143241310),
       (6, 0o431430040133400310431001340430043340100341310),
       (8, 0o134234110413334340434314140413323340141334110434333440414131340),
       (5, 0o114400010434000140430004340100044310),
       (8, 0o431343440424133340411431240212134120314411130433342140143314310),
       (8, 0o121321410341433230434141440334331330144244310311314430143434110),
       (8, 0o311423430434143140313341330324444130213213220213434120143443110),
       (8, 0o124211310134344210123134310443324240133133410341413330134333410),
       (8, 0o441312340143443410312141430431333140134142310342411330133434410),
       (8, 0o413334440141333110422423440113431210241332120444343440143241410),
       (5, 0o114400010334000130430004340100044310),
       (8, 0o141344310124343410313241230412334140314433130344422130133434410),
       (8, 0o341314230311442430334311130234131320342144330324434430222112220),
       (8, 0o222222120434411240331422330443124340343241430312143430411213140),
       (8, 0o143224110433433440341333330134223410341241330414334440413321140),
       (8, 0o434331340331434330124244310341331230414344440111321110434434140),
       (8, 0o444133440133343410143314310113213410412333140443433140143122410),
       (8, 0o414333340414133140231344120333434330444311340213333420133444110),
       (8, 0o433114440134133310444333340334414430243114320414334440143343110),
       (6, 0o144330010444300440133004410330034330100333310),
       (8, 0o143121310124444410134443210411414340133244110331441330234443320),
       (8, 0o134134310432141340114314310343412130444314440324433430131144210),
       (8, 0o441413340133144410432331340443343340344112430113433410234334120),
       (8, 0o124131310343344230411434440433313140431331340441443340134331410),
       (8, 0o413314240144334110314343430134334110431134340414334340124431110),
       (8, 0o314344130434414140433124340433434340133443310114113310414243140),
       (8, 0o341344130444134440311321430314234130343411130344334430114223410),
       (8, 0o443334140341331430431113440413431340143331110444313440311143430),
       (8, 0o443113340343431430341443430434413440313141330413344140131443110),
       (8, 0o443143340314143430331343130144414310324411430133434210133444310),
       (8, 0o114142310434433140123434310334414230143443310442344440133343410),
       (8, 0o341341430334334430142131310412434440143432110431312440144343310),
       (8, 0o343433330344211430433443440341144330144323410143141410231414420),
       (8, 0o434314440433121340341434330443133440313111430324243130141313210),
       (8, 0o143123310344123430341343430334414430443211340133234410133443310),
       (8, 0o313444330441434140311433430334141130234441320314344330134314110),
       (8, 0o141134310142334410344341430434312440331334330414334340434431140),
       (8, 0o414413340113413110344234130343443430344144430433123440133344310),
       (8, 0o344414330341414430333344430122341310124143210434132240134434310),
       (8, 0o311424330413234140242331120223143420113222210214333120134313110),
       (8, 0o431334240431412340121121310344231230441341440324114430122221210),
       (8, 0o222124120434413240133142310342414330124243410414112240113444110),
       (8, 0o233443120331231330431133340134441310342421330313314430211342120),
       (8, 0o424331140134324210133244310441134340123333410241221220214413420),
       (8, 0o412314340224334120222142220121234210341132230444311440134421410),
       (8, 0o244433220421312440134124210334141330142334310423114440122212210),
       (8, 0o412331440324423130243242220214134420141343110241224420143411410),
       (8, 0o222122120114343210244332120213214420313234130342433130113323410),
       (8, 0o314413230133142110432334340123143310242112220233433420122312310),
       (8, 0o311243430242343120222231420243322220112432410313423130143332110),
       (8, 0o221124220143423210433141440412313340124243110444212240223434420),
       (8, 0o311243430412343140224331120122322210112434210313432130143332110),
       (8, 0o122214210413234240342432130324423430114122210214344120124344110),
       (8, 0o433211440341423330124243410332421230424144340211222220143444110),
       (8, 0o313424230413342140344323130434243440112234310414434140122222110),
       (6, 0o311340030414400140433001140430034340100443310),
       (6, 0o343140030341400430313003430410011140300443130),
       (8, 0o133334410222242320414133240411332140244324120444411440142334410),
       (8, 0o344232430431434440121134310144321210232341420332314330144332310),
       (8, 0o121122310132344210344431330344412430314234430332444130134344310),
       (6, 0o114340010314300130144004110330034430100434310),
       (8, 0o434134340111331310341144130343411430143331410414313440131443110),
       (8, 0o314114330331344130434434340113411310414134140134443110134344310),
       (8, 0o431414340342334330331441430143142310134131410414343340134414110),
       (8, 0o234311320323411330344114230341433430314144430331111130431144340),
       (8, 0o114143310413434140131334110131413310441441340333331430434341340),
       (8, 0o134113110114342310314414130344314130434134440333444330112134310),
       (8, 0o314443330134124110413134340333444130143413310143213410134343410),
       (8, 0o341343430131443410131131310243431320414441440333413130143344310),
       (8, 0o111341310444433140313431430223434120314443230341343130133344410),
       (8, 0o313444430313144130111413110443443140233411420334443330144143310),
       (8, 0o114413310331444130113414310344341130134143410333444330134134310),
       (8, 0o134413310113433310311144130314443130444141140333314430133444310),
       (8, 0o343213430413314440441333140314323430434131140133134310144334310),
       (7, 0o414133040131440110444304340334011430230344320103434310),
       (8, 0o214123120324411130344144230443314440343244430313113430411433140),
       (8, 0o131134210343433330344421430413313440311344130314343130423231140),
       (8, 0o133444410431134340444333340134441410231414320134334310144341310),
       (8, 0o312143230134342110433432340443314340134433410313443330122334110),
       (8, 0o344112330434134440314434330434414140313114330342344130134343410),
       (8, 0o431443340413131340343441130344443430113413410333344130231443320),
       (8, 0o143414210143341410423343440443343240134133410434433340121434310),
       (7, 0o443334040134330410134203310144034310430334440104324310),
       (8, 0o132144310344431330343442430314314430131443110344344330131431410),
       (8, 0o123344310413434240131433110443233340344441430314343430134324110),
       (8, 0o434311340431413340321344330334431230434141340431134340133444310),
       (8, 0o413114140344433130344423430134314410234144320344344330113234410),
       (8, 0o323443430324341230311323230414344140331431130433434340141231310)])
    (CycleCode.dead_cons dead244 <|
      CycleCode.dead_cons dead599 <|
      CycleCode.dead_cons dead960 <|
      CycleCode.dead_cons dead963 <|
      CycleCode.dead_cons dead965 <|
      CycleCode.dead_cons dead985 <|
      CycleCode.dead_cons dead1013 <|
      CycleCode.dead_cons dead1046 <|
      CycleCode.dead_cons dead1087 <|
      CycleCode.dead_cons dead1190 <|
      CycleCode.dead_cons dead1219 <|
      CycleCode.dead_cons dead1266 <|
      CycleCode.dead_cons dead1277 <|
      CycleCode.dead_cons dead1549 <|
      CycleCode.dead_cons dead1851 <|
      CycleCode.dead_cons dead1865 <|
      CycleCode.dead_cons dead1891 <|
      CycleCode.dead_cons dead1920 <|
      CycleCode.dead_cons dead1942 <|
      CycleCode.dead_cons dead1943 <|
      CycleCode.dead_cons dead1950 <|
      CycleCode.dead_cons dead1957 <|
      CycleCode.dead_cons dead1958 <|
      CycleCode.dead_cons dead1959 <|
      CycleCode.dead_cons dead2147 <|
      CycleCode.dead_cons dead2196 <|
      CycleCode.dead_cons dead2220 <|
      CycleCode.dead_cons dead2241 <|
      CycleCode.dead_cons dead2256 <|
      CycleCode.dead_cons dead2271 <|
      CycleCode.dead_cons dead2274 <|
      CycleCode.dead_cons dead2276 <|
      CycleCode.dead_cons dead2282 <|
      CycleCode.dead_cons dead2313 <|
      CycleCode.dead_cons dead2325 <|
      CycleCode.dead_cons dead2344 <|
      CycleCode.dead_cons dead2366 <|
      CycleCode.dead_cons dead2378 <|
      CycleCode.dead_cons dead2398 <|
      CycleCode.dead_cons dead2404 <|
      CycleCode.dead_cons dead2427 <|
      CycleCode.dead_cons dead2428 <|
      CycleCode.dead_cons dead2441 <|
      CycleCode.dead_cons dead2455 <|
      CycleCode.dead_cons dead2462 <|
      CycleCode.dead_cons dead2464 <|
      CycleCode.dead_cons dead2465 <|
      CycleCode.dead_cons dead2475 <|
      CycleCode.dead_cons dead2493 <|
      CycleCode.dead_cons dead2498 <|
      CycleCode.dead_cons dead2499 <|
      CycleCode.dead_cons dead2502 <|
      CycleCode.dead_cons dead2505 <|
      CycleCode.dead_cons dead2510 <|
      CycleCode.dead_cons dead2515 <|
      CycleCode.dead_cons dead2517 <|
      CycleCode.dead_cons dead2520 <|
      CycleCode.dead_cons dead2522 <|
      CycleCode.dead_cons dead2529 <|
      CycleCode.dead_cons dead2537 <|
      CycleCode.dead_cons dead2538 <|
      CycleCode.dead_cons dead2540 <|
      CycleCode.dead_cons dead2543 <|
      CycleCode.dead_cons dead2545 <|
      CycleCode.dead_cons dead2557 <|
      CycleCode.dead_cons dead2558 <|
      CycleCode.dead_cons dead2560 <|
      CycleCode.dead_cons dead2561 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S4N0.RA1891
