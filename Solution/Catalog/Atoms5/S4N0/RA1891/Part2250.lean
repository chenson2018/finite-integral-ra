/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S4N0.RA1891.Base
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part306
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part322
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part368
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part532
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part639
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part755
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part856
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part863
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part930
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part947
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part977
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part978
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1042
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1110
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1121
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1157
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1185
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1213
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1239
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1256
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1258
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1273
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1300
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1412
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1426
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1474
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1485
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1502
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1531
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1545
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1639
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1670
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1739
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1847
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1870
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1871
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1886
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1891
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1935
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1954
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1988
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2005
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2034
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2091
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2130
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2133
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2141
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2175
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2180
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2183
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2187
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2190
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2217
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2231
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2232
public import Solution.Theory.Chunks9

/-!
# The refutation of $1891_{3013}$, part 2250
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S4N0.RA1891

open Cslib.RelationAlgebra

/-- The lemmas of part 2250. -/
def lemmas2250 : List CycleCode.ChunkLemma :=
  [⟨8, 0o431134440111433310244341120413411440341344130334333430143441310, 0, 1, 3, 4,
    [0x01300028410, 0x11200724801, 0x00200074810, 0x20500867410, 0x01300068410], [0, 1, 1, 2, 1,
    2, 3, 2, 1, 0, 0, 0, 0, 2, 1, 2, 3, 2, 1, 4]⟩,
   ⟨8, 0o333144430141344310144433410211311420123434110314441230144333110, 0, 1, 4, 3,
    [0x31012406578, 0x40273652801, 0x51142561087, 0x00300068510, 0x11000041578, 0x60628063715,
    0x71165240187, 0x81376528310, 0x90001625478, 0xa1114520687, 0xb0015046378], [0, 1, 2, 3, 4, 3,
    5, 6, 3, 4, 7, 8, 9, 7, 10]⟩,
   ⟨8, 0o333424230144231310432133440123344310132222210134313310121332310, 0, 1, 4, 4,
    [0xc0314728360, 0xd0785601247, 0xe0131605487, 0xf1160543187, 0x100053601748, 0x10400384715,
    0x00300048365, 0x111013406578, 0x121014350678, 0x21500861543, 0x131160453187, 0x140173150684,
    0x00300068543, 0x151010436578, 0x10400185734, 0x161004351678, 0x170200423806, 0x180572851364,
    0x191041536078, 0x01200034851, 0x1a0678423106, 0x1b1546853172], [0, 1, 2, 3, 0, 4, 5, 6, 7, 8,
    9, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 19, 19, 19, 20, 21, 2, 3, 20, 4, 7, 8, 9, 9, 10,
    11, 5]⟩,
   ⟨8, 0o141423210443133440334411430143343310442214440343343430123132410, 0, 1, 3, 4,
    [0x1c0246231850, 0x01300068210, 0x10200150862], [0, 1, 1, 1, 2, 1]⟩,
   ⟨8, 0o131343410244433320414131440331434130143444310133311410143343310, 0, 1, 4, 4,
    [0x1d0658034167, 0x1e1462187035, 0x1f1413482067, 0x200130672184, 0x210536812074,
    0x10400687310, 0x221120731684, 0x231304168732, 0x21400386701], [0, 1, 2, 3, 4, 5, 6, 0, 7,
    8]⟩,
   ⟨8, 0o444132340133344410124134310414413240433334140312414330134343110, 0, 1, 4, 2,
    [0x241576831042, 0x250224376801, 0x261782614037, 0x270010547238, 0x280537861042,
    0x291007512438, 0x01200073820, 0x10200042873], [0, 1, 0, 2, 3, 3, 4, 5, 5, 6, 7, 6, 7]⟩,
   ⟨8, 0o444211340134334410311434330111424110433131140431341340134343310, 0, 1, 2, 3,
    [0x01300068541, 0x2a1784326571, 0x2b0445286371, 0x2c0012407568, 0x2d0507851264, 0x10200471865,
    0x2e0315078246], [0, 1, 0, 2, 3, 4, 0, 0, 5, 6]⟩,
   ⟨8, 0o133414310413343340214143120311443130234134120324411330133444210, 0, 1, 4, 2,
    [0x170300328710, 0x2f0501876253, 0x301265273801, 0x310201563872], [0, 0, 1, 2, 3]⟩,
   ⟨8, 0o134124410314334330141134110443314440333231430414313340144333110, 0, 1, 3, 4,
    [0x01300048610, 0x20500847610, 0x320337068145, 0x331113064785, 0x340786120573, 0x350668273041,
    0x360157640183, 0x371783721064, 0x380513807264, 0x391781207364, 0x11200051876, 0x01100025086],
    [0, 0, 1, 2, 3, 4, 5, 6, 0, 0, 0, 0, 7, 8, 2, 3, 7, 8, 1, 9, 10, 2, 11, 6]⟩,
   ⟨8, 0o411334440344433130443441440131334410133343310344341330143433410, 0, 1, 3, 4,
    [0x3a0678652301, 0x3b0236752810, 0x00100047186, 0x3c1131527086, 0x11300738210, 0x3d0423587601,
    0x3e0410682457, 0x3f1786254710], [0, 1, 0, 2, 3, 2, 2, 4, 2, 5, 6, 2, 7, 2]⟩,
   ⟨8, 0o314443330143341110331444430133343310134431310443443340131434410, 0, 1, 3, 4,
    [0x00200023810, 0x400542876510, 0x410784265710, 0x11200243801], [0, 0, 0, 0, 1, 2, 3, 1]⟩]

/-- The networks of the lemmas of part 2250 are well formed and occur in no representation. -/
theorem dead2250 : ∀ p ∈ lemmas2250.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunkW _
    (auts := auts)
    (prev :=
      [lemmas306.map (fun l => (l.n, l.code)),
       lemmas322.map (fun l => (l.n, l.code)),
       lemmas368.map (fun l => (l.n, l.code)),
       lemmas532.map (fun l => (l.n, l.code)),
       lemmas639.map (fun l => (l.n, l.code)),
       lemmas755.map (fun l => (l.n, l.code)),
       lemmas856.map (fun l => (l.n, l.code)),
       lemmas863.map (fun l => (l.n, l.code)),
       lemmas930.map (fun l => (l.n, l.code)),
       lemmas947.map (fun l => (l.n, l.code)),
       lemmas977.map (fun l => (l.n, l.code)),
       lemmas978.map (fun l => (l.n, l.code)),
       lemmas1042.map (fun l => (l.n, l.code)),
       lemmas1110.map (fun l => (l.n, l.code)),
       lemmas1121.map (fun l => (l.n, l.code)),
       lemmas1157.map (fun l => (l.n, l.code)),
       lemmas1185.map (fun l => (l.n, l.code)),
       lemmas1213.map (fun l => (l.n, l.code)),
       lemmas1239.map (fun l => (l.n, l.code)),
       lemmas1256.map (fun l => (l.n, l.code)),
       lemmas1258.map (fun l => (l.n, l.code)),
       lemmas1273.map (fun l => (l.n, l.code)),
       lemmas1300.map (fun l => (l.n, l.code)),
       lemmas1412.map (fun l => (l.n, l.code)),
       lemmas1426.map (fun l => (l.n, l.code)),
       lemmas1474.map (fun l => (l.n, l.code)),
       lemmas1485.map (fun l => (l.n, l.code)),
       lemmas1502.map (fun l => (l.n, l.code)),
       lemmas1531.map (fun l => (l.n, l.code)),
       lemmas1545.map (fun l => (l.n, l.code)),
       lemmas1639.map (fun l => (l.n, l.code)),
       lemmas1670.map (fun l => (l.n, l.code)),
       lemmas1739.map (fun l => (l.n, l.code)),
       lemmas1847.map (fun l => (l.n, l.code)),
       lemmas1870.map (fun l => (l.n, l.code)),
       lemmas1871.map (fun l => (l.n, l.code)),
       lemmas1886.map (fun l => (l.n, l.code)),
       lemmas1891.map (fun l => (l.n, l.code)),
       lemmas1935.map (fun l => (l.n, l.code)),
       lemmas1954.map (fun l => (l.n, l.code)),
       lemmas1988.map (fun l => (l.n, l.code)),
       lemmas2005.map (fun l => (l.n, l.code)),
       lemmas2034.map (fun l => (l.n, l.code)),
       lemmas2091.map (fun l => (l.n, l.code)),
       lemmas2130.map (fun l => (l.n, l.code)),
       lemmas2133.map (fun l => (l.n, l.code)),
       lemmas2141.map (fun l => (l.n, l.code)),
       lemmas2175.map (fun l => (l.n, l.code)),
       lemmas2180.map (fun l => (l.n, l.code)),
       lemmas2183.map (fun l => (l.n, l.code)),
       lemmas2187.map (fun l => (l.n, l.code)),
       lemmas2190.map (fun l => (l.n, l.code)),
       lemmas2217.map (fun l => (l.n, l.code)),
       lemmas2231.map (fun l => (l.n, l.code)),
       lemmas2232.map (fun l => (l.n, l.code))])
    (refs :=
      [(37, 5), (53, 22), (47, 0), (8, 25), (8, 26), (5, 12), (46, 27), (6, 17), (44, 12),
       (23, 2), (3, 21), (8, 27), (11, 17), (11, 18), (16, 17), (22, 30), (11, 20), (17, 11),
       (34, 15), (11, 21), (4, 18), (14, 18), (19, 26), (32, 6), (2, 2), (35, 19), (11, 22),
       (41, 8), (27, 22), (20, 15), (28, 18), (26, 31), (42, 29), (0, 31), (42, 30), (30, 28),
       (50, 20), (31, 25), (17, 27), (10, 5), (49, 14), (9, 20), (51, 7), (33, 22), (7, 15),
       (38, 5), (52, 13), (54, 16), (18, 22), (40, 5), (12, 9), (29, 8), (43, 29), (48, 15),
       (1, 9), (36, 11), (45, 29), (36, 9), (13, 27), (15, 15), (25, 24), (24, 9), (39, 27),
       (21, 12), (41, 13), (41, 14)])
    (imports :=
      [(5, 0o114400010434000140430004340100044310),
       (6, 0o414330040114400110334004130430034340100344310),
       (6, 0o134430010413300340144004110340043430100334410),
       (8, 0o411333440114331110431441140343334330144331410413343440141434110),
       (8, 0o133414410141332310131443410433441340113131310434343140142443310),
       (8, 0o113144410344113130134443410334414330143414310334144430143443310),
       (8, 0o213143420433134140434133340134113310124414310433314240444314340),
       (8, 0o143334410314314430114233110414434140133334110434124340144343310),
       (8, 0o443113340141133410343343430314111430443113140243334420133413410),
       (8, 0o141334410434143440314331330414434140133314110314434330143343110),
       (8, 0o134134310114344310341144130143314410333331430444413340134433410),
       (8, 0o411424340311433130343441130423341440133243210134343310133433310),
       (8, 0o341433130321143430214321220112341110434314140423432340113234210),
       (8, 0o134411210131243310132434310133241310134122310221443320323324230),
       (8, 0o342314430311344430114132110334231130433134340134414310144323310),
       (8, 0o113341410442132140341443430141432410433411440331341330242443320),
       (8, 0o313134330423414140133433210123413310434343240324143330134344210),
       (8, 0o441413340123433410433441240142343310144143410413342440133434110),
       (8, 0o441143340134344410423331340414114240123433110443434240234313420),
       (8, 0o131344410442132340314441430414432140433414140334344330142443310),
       (8, 0o443232340332441430113433310313422130143343110342443430331343430),
       (8, 0o144413310421423440133444210343341330144143410433243440133434310),
       (8, 0o424112340134343210443334340114414410433133140412434340133343110),
       (6, 0o214340020113200110424004140430033240100424310),
       (8, 0o213443320321122130141333210131441410333411330413231340432343140),
       (8, 0o431344440144133310414411440323134130144414210234343420243114320),
       (8, 0o132442310134443310213342320113244110324443130132433210133424310),
       (8, 0o313144230413442140133243110414213340431443140314424330222421120),
       (8, 0o441313340133443410431441340433233340441141340133443410133421310),
       (8, 0o131412310432441340341341330344342430141141410332434430131431310),
       (8, 0o343143230113413410341313130134313410344441330443134440123134410),
       (8, 0o313114430411434140143313110431411440433143340434331340144143310),
       (8, 0o343141330343144430143443410433113440133413310411443340134413110),
       (8, 0o414133340134314110434324340113114310343334130443133440134213410),
       (8, 0o431134440341433330441411440331411430431341340334341330243141320),
       (8, 0o314334430132144110434314340313332330144314110434433440144134310),
       (8, 0o331243430243344320123211410443323240134433410313423330144134110),
       (8, 0o143311310443244440131333410443233340144121410421433440134324210),
       (8, 0o212131420441134140343432430314211430333313130441344340144323410),
       (8, 0o114233210343134130144234410414123440314314130433324140124314310),
       (8, 0o113334410442343140224233420443332240143334410414423440143333110),
       (8, 0o441134340324313430131241210434214340134331310324124330133424210),
       (8, 0o311344430114431110331241130411334340134441110334321330141434310),
       (8, 0o314314130131144110134144310423331340443114240234413420114433310),
       (8, 0o411143340131133110443321340334211430441413340133334410133221310),
       (8, 0o323134430141144210333223430411311340431313140314421330344231130),
       (8, 0o411341340343131130323441430314433230344413130131344410331444330),
       (8, 0o143324410244313420411123440113434110343231130424113440143243210),
       (8, 0o341414330341431430121241410334341230234141320324324330131434210),
       (8, 0o143443210143243410411343440311343130242421120423431440123432210),
       (8, 0o134134410413443340431334140131313310442341340314431430143332110),
       (8, 0o414433140433113140343444330114443410331313130443144340213441420),
       (8, 0o141343110334314430411431340112334110343431130343142430114333410),
       (8, 0o331441330131344310231441320144441310343431430311444430334443130),
       (8, 0o331314430144431310143441410334434430133143310434344340141443310),
       (8, 0o142341310144433410233132420314334330144443110341314430133334410),
       (8, 0o341443330131344410332341330414341340214432120343434130134434410),
       (8, 0o344411330313444430124434110343443230113144410331443130134343310),
       (8, 0o341334430111434410344331130344431430143344410334334430144343310),
       (8, 0o434143340434133340133444310334414330134413310433344340133444310),
       (8, 0o431443340343134330413441440431343140313413330443341140134433410),
       (8, 0o134344310443433340113444410313433130444443140334343430133444310),
       (8, 0o134314410334344330144344310413334440333134130414433340144433110),
       (8, 0o134313410343344330444434440313333430114134110333443130144334310),
       (8, 0o344433330343144430113434410313343130141313110443443440134331410),
       (8, 0o432314340343433330314442430134133110144144310334344430133414310)])
    (CycleCode.dead_cons dead306 <|
      CycleCode.dead_cons dead322 <|
      CycleCode.dead_cons dead368 <|
      CycleCode.dead_cons dead532 <|
      CycleCode.dead_cons dead639 <|
      CycleCode.dead_cons dead755 <|
      CycleCode.dead_cons dead856 <|
      CycleCode.dead_cons dead863 <|
      CycleCode.dead_cons dead930 <|
      CycleCode.dead_cons dead947 <|
      CycleCode.dead_cons dead977 <|
      CycleCode.dead_cons dead978 <|
      CycleCode.dead_cons dead1042 <|
      CycleCode.dead_cons dead1110 <|
      CycleCode.dead_cons dead1121 <|
      CycleCode.dead_cons dead1157 <|
      CycleCode.dead_cons dead1185 <|
      CycleCode.dead_cons dead1213 <|
      CycleCode.dead_cons dead1239 <|
      CycleCode.dead_cons dead1256 <|
      CycleCode.dead_cons dead1258 <|
      CycleCode.dead_cons dead1273 <|
      CycleCode.dead_cons dead1300 <|
      CycleCode.dead_cons dead1412 <|
      CycleCode.dead_cons dead1426 <|
      CycleCode.dead_cons dead1474 <|
      CycleCode.dead_cons dead1485 <|
      CycleCode.dead_cons dead1502 <|
      CycleCode.dead_cons dead1531 <|
      CycleCode.dead_cons dead1545 <|
      CycleCode.dead_cons dead1639 <|
      CycleCode.dead_cons dead1670 <|
      CycleCode.dead_cons dead1739 <|
      CycleCode.dead_cons dead1847 <|
      CycleCode.dead_cons dead1870 <|
      CycleCode.dead_cons dead1871 <|
      CycleCode.dead_cons dead1886 <|
      CycleCode.dead_cons dead1891 <|
      CycleCode.dead_cons dead1935 <|
      CycleCode.dead_cons dead1954 <|
      CycleCode.dead_cons dead1988 <|
      CycleCode.dead_cons dead2005 <|
      CycleCode.dead_cons dead2034 <|
      CycleCode.dead_cons dead2091 <|
      CycleCode.dead_cons dead2130 <|
      CycleCode.dead_cons dead2133 <|
      CycleCode.dead_cons dead2141 <|
      CycleCode.dead_cons dead2175 <|
      CycleCode.dead_cons dead2180 <|
      CycleCode.dead_cons dead2183 <|
      CycleCode.dead_cons dead2187 <|
      CycleCode.dead_cons dead2190 <|
      CycleCode.dead_cons dead2217 <|
      CycleCode.dead_cons dead2231 <|
      CycleCode.dead_cons dead2232 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S4N0.RA1891
