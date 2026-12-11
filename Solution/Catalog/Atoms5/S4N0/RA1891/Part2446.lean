/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S4N0.RA1891.Base
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part210
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part441
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part457
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part469
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part528
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part594
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part671
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part720
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part728
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part753
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part801
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part837
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part841
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part873
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part892
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part924
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part951
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1013
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1028
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1112
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1127
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1136
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1154
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1179
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1215
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1249
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1250
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1251
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1256
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1294
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1358
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1480
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1515
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1571
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1617
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1624
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1626
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1635
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1693
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1848
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1886
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1891
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1897
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1935
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1936
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1941
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2003
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2050
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2076
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2080
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2123
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2134
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2144
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2166
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2179
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2185
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2196
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2197
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2212
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2216
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2231
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2240
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2262
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2281
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2284
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2332
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2344
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2352
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2365
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2380
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2426
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2438
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2441
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2442
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2443
public import Solution.Theory.Chunks9

/-!
# The refutation of $1891_{3013}$, part 2446
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S4N0.RA1891

open Cslib.RelationAlgebra

/-- The lemmas of part 2446. -/
def lemmas2446 : List CycleCode.ChunkLemma :=
  [⟨8, 0o141114310243232420413341440443113140343123430144333410132413410, 0, 1, 4, 4,
    [0x01537846501, 0x10130621584, 0x20531852740, 0x30146150382, 0x40043156028, 0x51608473152,
    0x60450184273, 0x70004317528, 0x80252316804, 0x91300538204, 0xa1467483510, 0xb1503857421,
    0xc1314608253, 0xd0245013827, 0xe0174105382], [0, 1, 2, 3, 4, 5, 6, 6, 7, 8, 9, 0, 10, 11, 11,
    12, 13, 14]⟩,
   ⟨8, 0o433234140132312310114343310244322120243334420134134410112433310, 0, 1, 3, 3,
    [0xf1040352718, 0x100658306417, 0x110257043821, 0x120434682571, 0x130027503418, 0x90300458207,
    0x141608531047, 0x151170435182, 0x161301538427, 0x171132145087, 0x181435187204,
    0x191371508342, 0x1a0404385271, 0x1b1034510728, 0x1c1024103578, 0x1d0638750142,
    0x1e1010374528], [0, 1, 2, 0, 2, 0, 3, 2, 4, 5, 6, 4, 5, 6, 7, 8, 7, 8, 9, 10, 11, 1, 11, 11,
    12, 13, 14, 13, 14, 15, 15, 16]⟩,
   ⟨8, 0o134144410443411340141334410122313410314441230334132130241334320, 0, 1, 2, 4,
    [0x1f0520817365, 0x201782514736, 0x211371328065, 0x220668542731, 0x231001657328,
    0x241460587213, 0x250326758413, 0x260312748360, 0x271056271308, 0x281010623578,
    0x291372138456], [0, 1, 2, 3, 4, 5, 6, 2, 5, 7, 8, 9, 10, 9]⟩,
   ⟨8, 0o434113440432313340314434330114112110343134130343144430343313430, 0, 1, 4, 4,
    [0x2a1450681472], [0]⟩,
   ⟨8, 0o443313440344233430131413410144434310143121410233344420143143310, 0, 1, 2, 3,
    [0x2b1618027634, 0x2c0202107843, 0x2d0567801342, 0x2e1036017248, 0x2f0400086754,
    0x301016307248, 0x311007136248, 0x320213607842, 0x330027361048, 0x340782076134,
    0x351027014368, 0x360312078364, 0x371410782346, 0x380526874310, 0x391423687410,
    0x3a0114372680, 0x3b0172304186], [0, 1, 2, 1, 3, 1, 2, 1, 3, 4, 5, 6, 7, 8, 4, 9, 10, 11, 12,
    9, 10, 11, 12, 4, 13, 14, 15, 16, 4]⟩,
   ⟨8, 0o114342310434423140321144330312434230114441110232212120233444320, 0, 1, 4, 4,
    [0x3c0785674320, 0x3d0102573486], [0, 1]⟩,
   ⟨8, 0o343132330314421430443243140242214420123343410242222220231423420, 0, 1, 4, 4,
    [0x3e1527815360, 0x3f0557832106, 0x401156170283, 0x410026507138, 0x421608524637,
    0x431464085237, 0x440225036817, 0x450371508623, 0x461658160723, 0x471373628051], [0, 1, 2, 0,
    3, 1, 2, 4, 0, 3, 5, 1, 6, 7, 8, 6, 9, 7, 8, 6, 9, 7]⟩,
   ⟨8, 0o144214310341342430144314410133421410142134310414433440132142110, 0, 1, 4, 4,
    [0x481787364052, 0x490246235817, 0x4a0783760452, 0x4b0364358271, 0x4c0353648217,
    0x4d1253246871, 0x4e0145273081], [0, 1, 2, 3, 4, 5, 6]⟩,
   ⟨8, 0o411123340433443140341311330414113440134241110233434320133114310, 0, 1, 4, 4,
    [0x4f1010352468, 0x2f1100040786, 0x500400783610, 0x511787453061, 0x521243507816,
    0x530147615083, 0x540608516347, 0x551150146783, 0x2f0100004183, 0x560783756410,
    0x571537854601, 0x580143102586, 0x590014235068, 0x5a1035402168], [0, 1, 0, 2, 3, 2, 4, 2, 5,
    2, 6, 2, 7, 8, 8, 9, 10, 11, 12, 13, 13]⟩]

/-- The networks of the lemmas of part 2446 are well formed and occur in no representation. -/
theorem dead2446 : ∀ p ∈ lemmas2446.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunkW _
    (auts := auts)
    (prev :=
      [lemmas210.map (fun l => (l.n, l.code)),
       lemmas441.map (fun l => (l.n, l.code)),
       lemmas457.map (fun l => (l.n, l.code)),
       lemmas469.map (fun l => (l.n, l.code)),
       lemmas528.map (fun l => (l.n, l.code)),
       lemmas594.map (fun l => (l.n, l.code)),
       lemmas671.map (fun l => (l.n, l.code)),
       lemmas720.map (fun l => (l.n, l.code)),
       lemmas728.map (fun l => (l.n, l.code)),
       lemmas753.map (fun l => (l.n, l.code)),
       lemmas801.map (fun l => (l.n, l.code)),
       lemmas837.map (fun l => (l.n, l.code)),
       lemmas841.map (fun l => (l.n, l.code)),
       lemmas873.map (fun l => (l.n, l.code)),
       lemmas892.map (fun l => (l.n, l.code)),
       lemmas924.map (fun l => (l.n, l.code)),
       lemmas951.map (fun l => (l.n, l.code)),
       lemmas1013.map (fun l => (l.n, l.code)),
       lemmas1028.map (fun l => (l.n, l.code)),
       lemmas1112.map (fun l => (l.n, l.code)),
       lemmas1127.map (fun l => (l.n, l.code)),
       lemmas1136.map (fun l => (l.n, l.code)),
       lemmas1154.map (fun l => (l.n, l.code)),
       lemmas1179.map (fun l => (l.n, l.code)),
       lemmas1215.map (fun l => (l.n, l.code)),
       lemmas1249.map (fun l => (l.n, l.code)),
       lemmas1250.map (fun l => (l.n, l.code)),
       lemmas1251.map (fun l => (l.n, l.code)),
       lemmas1256.map (fun l => (l.n, l.code)),
       lemmas1294.map (fun l => (l.n, l.code)),
       lemmas1358.map (fun l => (l.n, l.code)),
       lemmas1480.map (fun l => (l.n, l.code)),
       lemmas1515.map (fun l => (l.n, l.code)),
       lemmas1571.map (fun l => (l.n, l.code)),
       lemmas1617.map (fun l => (l.n, l.code)),
       lemmas1624.map (fun l => (l.n, l.code)),
       lemmas1626.map (fun l => (l.n, l.code)),
       lemmas1635.map (fun l => (l.n, l.code)),
       lemmas1693.map (fun l => (l.n, l.code)),
       lemmas1848.map (fun l => (l.n, l.code)),
       lemmas1886.map (fun l => (l.n, l.code)),
       lemmas1891.map (fun l => (l.n, l.code)),
       lemmas1897.map (fun l => (l.n, l.code)),
       lemmas1935.map (fun l => (l.n, l.code)),
       lemmas1936.map (fun l => (l.n, l.code)),
       lemmas1941.map (fun l => (l.n, l.code)),
       lemmas2003.map (fun l => (l.n, l.code)),
       lemmas2050.map (fun l => (l.n, l.code)),
       lemmas2076.map (fun l => (l.n, l.code)),
       lemmas2080.map (fun l => (l.n, l.code)),
       lemmas2123.map (fun l => (l.n, l.code)),
       lemmas2134.map (fun l => (l.n, l.code)),
       lemmas2144.map (fun l => (l.n, l.code)),
       lemmas2166.map (fun l => (l.n, l.code)),
       lemmas2179.map (fun l => (l.n, l.code)),
       lemmas2185.map (fun l => (l.n, l.code)),
       lemmas2196.map (fun l => (l.n, l.code)),
       lemmas2197.map (fun l => (l.n, l.code)),
       lemmas2212.map (fun l => (l.n, l.code)),
       lemmas2216.map (fun l => (l.n, l.code)),
       lemmas2231.map (fun l => (l.n, l.code)),
       lemmas2240.map (fun l => (l.n, l.code)),
       lemmas2262.map (fun l => (l.n, l.code)),
       lemmas2281.map (fun l => (l.n, l.code)),
       lemmas2284.map (fun l => (l.n, l.code)),
       lemmas2332.map (fun l => (l.n, l.code)),
       lemmas2344.map (fun l => (l.n, l.code)),
       lemmas2352.map (fun l => (l.n, l.code)),
       lemmas2365.map (fun l => (l.n, l.code)),
       lemmas2380.map (fun l => (l.n, l.code)),
       lemmas2426.map (fun l => (l.n, l.code)),
       lemmas2438.map (fun l => (l.n, l.code)),
       lemmas2441.map (fun l => (l.n, l.code)),
       lemmas2442.map (fun l => (l.n, l.code)),
       lemmas2443.map (fun l => (l.n, l.code))])
    (refs :=
      [(1, 14), (33, 10), (13, 28), (73, 24), (73, 25), (37, 24), (24, 6), (0, 8), (43, 10),
       (17, 16), (16, 27), (4, 17), (47, 11), (35, 26), (31, 3), (2, 15), (16, 30), (48, 2),
       (16, 31), (30, 3), (18, 30), (73, 26), (53, 15), (45, 16), (38, 12), (21, 5), (49, 6),
       (20, 27), (36, 3), (23, 7), (19, 14), (73, 28), (46, 18), (69, 15), (3, 16), (6, 17),
       (66, 8), (11, 13), (11, 14), (29, 19), (40, 16), (12, 2), (72, 26), (56, 27), (34, 31),
       (39, 31), (59, 17), (41, 5), (42, 12), (14, 6), (14, 1), (72, 28), (63, 5), (52, 22),
       (58, 9), (65, 7), (5, 8), (14, 7), (27, 20), (26, 25), (9, 19), (74, 0), (10, 9), (10, 10),
       (70, 7), (72, 20), (55, 0), (62, 9), (32, 11), (61, 14), (28, 24), (25, 2), (15, 9),
       (44, 10), (15, 10), (73, 7), (67, 5), (64, 18), (22, 4), (54, 16), (60, 22), (71, 25),
       (70, 28), (57, 25), (68, 31), (74, 4), (51, 24), (50, 26), (8, 21), (7, 30), (8, 22)])
    (imports :=
      [(8, 0o113414310411343140114333110331441130224134320344431230133344410),
       (8, 0o333411430241441320232143420131441310343142330341411430341443430),
       (8, 0o411314340431431140313441330344431130144143410134344410131444310),
       (8, 0o434141440322312330314414230411312140344434130331141430142134310),
       (8, 0o434414140413333340331144130243143320224131420444313240113414410),
       (8, 0o314413330144341110134334410133144310314134330413433140431314140),
       (8, 0o431434140141433310431441440313341330414341140134343110113434310),
       (8, 0o131344410431443340411331340431431140413441340334431130143343310),
       (8, 0o313214430312144130433343140341322330124113410444431240144434410),
       (6, 0o144330010444300440133004410330034330100333310),
       (8, 0o131424210141334310333411430143341310134233410434343340124134310),
       (8, 0o433413140411343340141233110334441430113131310343424130113343410),
       (8, 0o441314340311333430212241120333431130244132320444323440133444410),
       (8, 0o413444140431134140134433310441441340331414430234341320114341310),
       (8, 0o143413110314444430134413110434444340133144310333444330214143320),
       (8, 0o421343140434114240122311310344334230411412440313134130414131140),
       (8, 0o414113340131133110322424330231111220314112330433341140433214340),
       (8, 0o341144330132434410333311330214412320124443110134334210134144310),
       (8, 0o221212420314134230331411130143324310431111440332343330444131340),
       (8, 0o343241130312341430411343140331322130241431320441431440311431430),
       (7, 0o314433030143140110342204430133043410410312340403423140),
       (8, 0o142431410443144440213132420133243110433313340411413340144323110),
       (8, 0o134444110434313340131344310322244330113431210344132130413423440),
       (8, 0o232143220133414310341432330143413410334441430413143340124344110),
       (8, 0o133224210434331340431133340314324330414231140434314140421334340),
       (8, 0o341124430414331440331131130444414340112231410224314120341342230),
       (8, 0o333431130211434320112243110423341140433342240311323330414433140),
       (8, 0o213422120134433110434333340131444310144244310412331440213344120),
       (8, 0o314234230342143130134344410431422340121314310434431240423441340),
       (8, 0o421342240143312210314331430431433140133434310412131340422343140),
       (8, 0o133341410414344340221233120444134240133431410331424330244313320),
       (8, 0o313434130224413120421133240411344240113341110344111130413333440),
       (8, 0o143221310142343410414333440231122120313234330111431110433313140),
       (8, 0o313231430143214110433433440143123310214323420141143110344314430),
       (8, 0o344413130311144430113434110241241120433113440143441310114323410),
       (8, 0o214334220143143110314344430431433140132314310434431340123442310),
       (8, 0o133131410423423340441433240113313410331341130441243340143331410),
       (8, 0o441123340144413410324411430313414230144244110213143420133144110),
       (8, 0o342411230421343440421142240214341220442131140341414430123432410),
       (8, 0o314434430311414130344444130313141430123344110334143230244413320),
       (8, 0o214143320143432110343134430413413440313443130443313140132343410),
       (8, 0o331134130444213340132411410313414330213322120134143110313143330),
       (8, 0o431344340434133340114341310344134130344414430314334430133414110),
       (8, 0o412443340212141120434432140121342310344414230333441430131334310),
       (7, 0o231241020133440310424301340133023210410444340101433110),
       (8, 0o413344240443331140231423420134333310442431340114344410421232140),
       (8, 0o343411130443232440134323410423443340143124210321333430312243230),
       (5, 0o114400010434000140430004340100044310),
       (8, 0o431423440343231330441141440343243430141221410323313430141421210),
       (8, 0o314443230443142140342344430311443430231412120323431330122441210),
       (8, 0o431334240433311340341421330424333440131331210424144340421231240),
       (8, 0o112234210343434130443132440334123430143343310424314440424313240),
       (8, 0o321131430312214230431341140433312340344321330441133440144434410),
       (8, 0o142312410344433430134422410334434330133144310312344330143243110),
       (8, 0o213343420313124130423343140134333210124413310413234240444434140),
       (8, 0o144233410324434430314434230413224140132344110133343310344322330),
       (8, 0o231412320144433310113321410333444130144143310432333440133244310),
       (8, 0o124132410344134230133444410214214320443313140332344430144423310),
       (8, 0o443233140134444410314333330141424110233344420133431310214343320),
       (8, 0o134334410134232310314344330412334140444324140334332430142434310),
       (8, 0o214231420413214140134434110434323340314324330141144110344334430),
       (8, 0o343444330141114410123343410344141230334413430234134320134414310),
       (8, 0o412413340123144110313232230222243120343113230343422430134323410),
       (8, 0o424324340113233210414424140123433110244224220224343420133244210),
       (8, 0o423341340241313220222323420441131240334432430111131310333214130),
       (8, 0o434321140313241330442424140323433430211222220241443120411241440),
       (8, 0o333214430113133310434333140331423330124114310344331230143344410),
       (8, 0o111433410233324120333441330213343320433333140143243310144433410),
       (8, 0o341422330443124440314231430442143140223214420412222240234313120),
       (8, 0o243133120224222420423343240414314240224323120443234240112434410),
       (8, 0o124334310313123230222224120143333210434312440414223340133234110),
       (8, 0o144143210313432430311424130234213120323441330323344230222223220),
       (8, 0o421133140213431220112311110324413130314342230113334110311144130),
       (8, 0o431133440313141330141411110424213440134311210433444340441124340),
       (8, 0o231434120212141320134411110243342320411314440134443110411131340),
       (8, 0o413131440111343110421243140444311240234331420141424310443434440),
       (8, 0o431143440112142310413411140333412130243413320413443440442143140),
       (8, 0o331433430111223310442131140343441430113322410433213140343343330),
       (8, 0o134141310444143340111344410233414120224411320411433240433444140),
       (8, 0o144233310314143430313444130143324110131313410443443340133431410),
       (6, 0o414330040114400110334004130430034340100344310),
       (8, 0o311134330111434110431431140313411330344341130414343440334344130),
       (8, 0o341113430331144430114431310431411140343114330343441430344343430),
       (8, 0o134311410431341340443334340314331430144133110441434440141334410),
       (8, 0o411341340143124110344311430434333440334414330411234340134134110),
       (8, 0o144314310114433410334344130412334340344144130314332430133434110),
       (8, 0o341114430143434410141331410433113440343141330414333440144313110),
       (8, 0o143343410311344430411333140431431140413431340433431140144343310),
       (8, 0o441131340341433430123441410314311230144343110441344440133434410),
       (8, 0o423314440143133210113443410443333140141113410344343430143431410),
       (8, 0o333144430411433340113443110414311140233443120334344330143433310)])
    (CycleCode.dead_cons dead210 <|
      CycleCode.dead_cons dead441 <|
      CycleCode.dead_cons dead457 <|
      CycleCode.dead_cons dead469 <|
      CycleCode.dead_cons dead528 <|
      CycleCode.dead_cons dead594 <|
      CycleCode.dead_cons dead671 <|
      CycleCode.dead_cons dead720 <|
      CycleCode.dead_cons dead728 <|
      CycleCode.dead_cons dead753 <|
      CycleCode.dead_cons dead801 <|
      CycleCode.dead_cons dead837 <|
      CycleCode.dead_cons dead841 <|
      CycleCode.dead_cons dead873 <|
      CycleCode.dead_cons dead892 <|
      CycleCode.dead_cons dead924 <|
      CycleCode.dead_cons dead951 <|
      CycleCode.dead_cons dead1013 <|
      CycleCode.dead_cons dead1028 <|
      CycleCode.dead_cons dead1112 <|
      CycleCode.dead_cons dead1127 <|
      CycleCode.dead_cons dead1136 <|
      CycleCode.dead_cons dead1154 <|
      CycleCode.dead_cons dead1179 <|
      CycleCode.dead_cons dead1215 <|
      CycleCode.dead_cons dead1249 <|
      CycleCode.dead_cons dead1250 <|
      CycleCode.dead_cons dead1251 <|
      CycleCode.dead_cons dead1256 <|
      CycleCode.dead_cons dead1294 <|
      CycleCode.dead_cons dead1358 <|
      CycleCode.dead_cons dead1480 <|
      CycleCode.dead_cons dead1515 <|
      CycleCode.dead_cons dead1571 <|
      CycleCode.dead_cons dead1617 <|
      CycleCode.dead_cons dead1624 <|
      CycleCode.dead_cons dead1626 <|
      CycleCode.dead_cons dead1635 <|
      CycleCode.dead_cons dead1693 <|
      CycleCode.dead_cons dead1848 <|
      CycleCode.dead_cons dead1886 <|
      CycleCode.dead_cons dead1891 <|
      CycleCode.dead_cons dead1897 <|
      CycleCode.dead_cons dead1935 <|
      CycleCode.dead_cons dead1936 <|
      CycleCode.dead_cons dead1941 <|
      CycleCode.dead_cons dead2003 <|
      CycleCode.dead_cons dead2050 <|
      CycleCode.dead_cons dead2076 <|
      CycleCode.dead_cons dead2080 <|
      CycleCode.dead_cons dead2123 <|
      CycleCode.dead_cons dead2134 <|
      CycleCode.dead_cons dead2144 <|
      CycleCode.dead_cons dead2166 <|
      CycleCode.dead_cons dead2179 <|
      CycleCode.dead_cons dead2185 <|
      CycleCode.dead_cons dead2196 <|
      CycleCode.dead_cons dead2197 <|
      CycleCode.dead_cons dead2212 <|
      CycleCode.dead_cons dead2216 <|
      CycleCode.dead_cons dead2231 <|
      CycleCode.dead_cons dead2240 <|
      CycleCode.dead_cons dead2262 <|
      CycleCode.dead_cons dead2281 <|
      CycleCode.dead_cons dead2284 <|
      CycleCode.dead_cons dead2332 <|
      CycleCode.dead_cons dead2344 <|
      CycleCode.dead_cons dead2352 <|
      CycleCode.dead_cons dead2365 <|
      CycleCode.dead_cons dead2380 <|
      CycleCode.dead_cons dead2426 <|
      CycleCode.dead_cons dead2438 <|
      CycleCode.dead_cons dead2441 <|
      CycleCode.dead_cons dead2442 <|
      CycleCode.dead_cons dead2443 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S4N0.RA1891
