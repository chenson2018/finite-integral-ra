/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S4N0.RA1891.Base
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part103
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part115
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part143
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part249
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part298
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part344
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part471
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part580
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part609
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part874
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part879
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part953
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1013
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1221
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1295
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1344
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1415
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1469
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1581
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1599
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1750
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1826
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1871
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1891
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1896
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1929
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1954
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1956
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1964
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1969
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1980
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1986
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2025
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2119
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2130
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2133
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2175
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2193
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2201
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2214
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2216
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2231
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2249
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2250
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2254
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2261
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2265
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2274
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2275
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2277
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2278
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2279
public import Solution.Theory.Chunks9

/-!
# The refutation of $1891_{3013}$, part 2285
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S4N0.RA1891

open Cslib.RelationAlgebra

/-- The lemmas of part 2285. -/
def lemmas2285 : List CycleCode.ChunkLemma :=
  [⟨8, 0o134144310414433340313444130423314140231443220334343330133431310, 0, 1, 4, 3,
    [0x00006175428, 0x11367258410, 0x20224576810, 0x31347568210, 0x40001563728, 0x51200067810,
    0x61464782510, 0x70346728510, 0x81780657142], [0, 1, 2, 3, 4, 0, 5, 6, 7, 8, 5]⟩,
   ⟨8, 0o342243330331444430411432340313321130222441120333443230134332310, 0, 1, 4, 3,
    [0x00002156478, 0x11325768410, 0x91167053184, 0x20274652810, 0x31345628710], [0, 1, 2, 3, 4,
    0]⟩,
   ⟨8, 0o443113440233133420324333330244413220222114420333334230143342310, 0, 1, 3, 4,
    [0x51300028710, 0x20256472801, 0x31367428501, 0x70362758401, 0x00012074658, 0x11327548601,
    0xa1015743068], [0, 0, 1, 2, 3, 4, 5, 1, 2, 6, 4]⟩,
   ⟨8, 0o441333140331143430444341340333231430243314320123433410313423230, 0, 1, 4, 4,
    [0x51200036870, 0xb0354638107, 0xc0225071863, 0xd1351638047, 0x00668351407, 0xe1431587640,
    0xf1404587163, 0x101351028763, 0x111000217458], [0, 1, 2, 0, 3, 4, 5, 6, 0, 0, 1, 7, 0, 8]⟩,
   ⟨8, 0o233344420131444310123413310143431210344443430334443430144144310, 0, 1, 3, 4,
    [0x50200034810, 0x10334728610, 0x60436487210, 0x30364238710, 0x71363478210, 0x21276243810,
    0x120100451087, 0x131120641587, 0x80780324167, 0x01003142678], [0, 0, 0, 0, 0, 1, 2, 1, 2, 3,
    3, 4, 5, 4, 6, 6, 7, 8, 9]⟩,
   ⟨8, 0o332341430224421320144342210224134420343444230411234440341413130, 0, 1, 1, 3,
    [0x141073510428, 0x151554831702, 0x161507815362, 0x170270413852, 0x181205173826,
    0x191451783420, 0x1a1784317052], [0, 1, 2, 3, 4, 5, 6]⟩,
   ⟨8, 0o323144330114431210221133120343214230343441430344313430331323430, 0, 1, 4, 4,
    [0x1b0783725106, 0x51200073860, 0xb0324378106, 0x00638721406, 0x1c0787312560, 0x1d0352138760],
    [0, 1, 2, 3, 4, 5, 4]⟩,
   ⟨8, 0o132143410422433340123142210243112220232443420333313330143412310, 0, 1, 3, 4,
    [0x1e0056107328, 0x1f0075036128, 0x51300068710, 0x201127603581, 0x51100001482, 0x211005237618,
    0x120300018576, 0x221056103728], [0, 1, 2, 3, 4, 4, 5, 6, 0, 1, 3, 7, 4, 2, 2, 2]⟩,
   ⟨8, 0o441313440334431430143431310341434430113143410423341140141343210, 0, 1, 3, 3,
    [0x231786254710, 0x240163270485, 0x250445781206, 0x260678605423, 0x271678635420,
    0x51100006185, 0x51300068054, 0x280200574860, 0x291560823147, 0x50100072486, 0x50200074860,
    0x2a1576805432, 0x51100013087, 0x2b0006273458], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 5, 8, 10, 11,
    5, 6, 7, 12, 13, 12, 9]⟩,
   ⟨8, 0o213214120221242120443133240334421430143123310444414440112343410, 0, 1, 4, 3,
    [0x210005463218, 0x200143206581, 0x1e1052103648, 0x50300028310, 0x121300018532,
    0x1f1035062148, 0x50100001784], [0, 1, 2, 3, 3, 3, 3, 3, 4, 5, 5, 6]⟩,
   ⟨8, 0o333444430144313310444443440313144430321434130224143220343411230, 0, 1, 3, 4,
    [0x2c0376248510, 0x51400086740, 0x280300738056, 0x2d1224307816, 0x2e1230742816,
    0x2f0340268715, 0x300240712853, 0x311220347851, 0x321780432715, 0x330547850261,
    0x341234702816], [0, 1, 2, 3, 4, 5, 3, 0, 1, 6, 7, 5, 8, 9, 10, 9]⟩,
   ⟨8, 0o433431240143131310244323420443243440142314410421333440121222210, 0, 1, 3, 3,
    [0x350134217586, 0x360432485671, 0x371257162843, 0x381335178462, 0x390215762834,
    0x3a1021356078, 0x3b0787326145, 0x3c0274156832, 0x3d1063012578], [0, 1, 2, 3, 4, 5, 6, 7, 8]⟩]

/-- The networks of the lemmas of part 2285 are well formed and occur in no representation. -/
theorem dead2285 : ∀ p ∈ lemmas2285.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunkW _
    (auts := auts)
    (prev :=
      [lemmas103.map (fun l => (l.n, l.code)),
       lemmas115.map (fun l => (l.n, l.code)),
       lemmas143.map (fun l => (l.n, l.code)),
       lemmas249.map (fun l => (l.n, l.code)),
       lemmas298.map (fun l => (l.n, l.code)),
       lemmas344.map (fun l => (l.n, l.code)),
       lemmas471.map (fun l => (l.n, l.code)),
       lemmas580.map (fun l => (l.n, l.code)),
       lemmas609.map (fun l => (l.n, l.code)),
       lemmas874.map (fun l => (l.n, l.code)),
       lemmas879.map (fun l => (l.n, l.code)),
       lemmas953.map (fun l => (l.n, l.code)),
       lemmas1013.map (fun l => (l.n, l.code)),
       lemmas1221.map (fun l => (l.n, l.code)),
       lemmas1295.map (fun l => (l.n, l.code)),
       lemmas1344.map (fun l => (l.n, l.code)),
       lemmas1415.map (fun l => (l.n, l.code)),
       lemmas1469.map (fun l => (l.n, l.code)),
       lemmas1581.map (fun l => (l.n, l.code)),
       lemmas1599.map (fun l => (l.n, l.code)),
       lemmas1750.map (fun l => (l.n, l.code)),
       lemmas1826.map (fun l => (l.n, l.code)),
       lemmas1871.map (fun l => (l.n, l.code)),
       lemmas1891.map (fun l => (l.n, l.code)),
       lemmas1896.map (fun l => (l.n, l.code)),
       lemmas1929.map (fun l => (l.n, l.code)),
       lemmas1954.map (fun l => (l.n, l.code)),
       lemmas1956.map (fun l => (l.n, l.code)),
       lemmas1964.map (fun l => (l.n, l.code)),
       lemmas1969.map (fun l => (l.n, l.code)),
       lemmas1980.map (fun l => (l.n, l.code)),
       lemmas1986.map (fun l => (l.n, l.code)),
       lemmas2025.map (fun l => (l.n, l.code)),
       lemmas2119.map (fun l => (l.n, l.code)),
       lemmas2130.map (fun l => (l.n, l.code)),
       lemmas2133.map (fun l => (l.n, l.code)),
       lemmas2175.map (fun l => (l.n, l.code)),
       lemmas2193.map (fun l => (l.n, l.code)),
       lemmas2201.map (fun l => (l.n, l.code)),
       lemmas2214.map (fun l => (l.n, l.code)),
       lemmas2216.map (fun l => (l.n, l.code)),
       lemmas2231.map (fun l => (l.n, l.code)),
       lemmas2249.map (fun l => (l.n, l.code)),
       lemmas2250.map (fun l => (l.n, l.code)),
       lemmas2254.map (fun l => (l.n, l.code)),
       lemmas2261.map (fun l => (l.n, l.code)),
       lemmas2265.map (fun l => (l.n, l.code)),
       lemmas2274.map (fun l => (l.n, l.code)),
       lemmas2275.map (fun l => (l.n, l.code)),
       lemmas2277.map (fun l => (l.n, l.code)),
       lemmas2278.map (fun l => (l.n, l.code)),
       lemmas2279.map (fun l => (l.n, l.code))])
    (refs :=
      [(51, 20), (48, 24), (29, 15), (13, 13), (24, 8), (23, 5), (6, 31), (5, 14), (21, 8),
       (25, 7), (34, 11), (19, 22), (39, 26), (18, 4), (39, 5), (31, 4), (39, 28), (12, 16),
       (36, 0), (42, 28), (22, 5), (32, 24), (40, 14), (45, 3), (40, 17), (38, 8), (51, 21),
       (26, 28), (37, 16), (38, 2), (1, 12), (3, 3), (49, 25), (7, 9), (1, 14), (2, 5), (43, 5),
       (9, 22), (46, 0), (16, 16), (41, 22), (0, 22), (47, 21), (14, 14), (20, 1), (4, 3), (4, 5),
       (10, 31), (44, 26), (50, 31), (11, 5), (35, 27), (4, 4), (49, 26), (17, 16), (28, 3),
       (30, 23), (15, 12), (8, 4), (33, 13), (27, 6), (8, 5)])
    (imports :=
      [(8, 0o313433430314144130443333140344444430333313430213434320144343110),
       (8, 0o133314410341334330412443440143331110143132410444343440144433410),
       (8, 0o234413320341133330341444430134341410433111340343344330133433410),
       (8, 0o341124430413334440314331130334413130143234310444334440144343410),
       (8, 0o143133410433433440413333340414413140122343110413334240143342110),
       (5, 0o114400010434000140430004340100044310),
       (8, 0o113334410332444130134343310114332310444344140334434430144434310),
       (8, 0o142433310144433410433432440133344310134343310443343340133334410),
       (8, 0o334143130434144340314134330434414140333414330443414340214343420),
       (8, 0o434134440432412340421344340131312210224341320444131240142434410),
       (8, 0o443214340342421430413313440234422120242143320444234440131142410),
       (8, 0o434134440331321330134344310143311310444334440334233430141434310),
       (8, 0o423111240443134240134333410314313330444114140311334430124334110),
       (8, 0o443133340333444430144433310144413410333344430213444320134343110),
       (8, 0o334414430434344340134334310143344310311134430444433140244331420),
       (8, 0o233144420331444330134433310334411330434444340334444330144344310),
       (8, 0o433134340413433340231443120341213330141341410344341430133421410),
       (6, 0o144330010444300440133004410330034330100333310),
       (6, 0o134430010413300340144004110340043430100334410),
       (8, 0o433443340331143330431123340411441340333411130443411340133243410),
       (8, 0o441323140334241430431311340433434340111221310243433120411141440),
       (8, 0o113443310323212130141133210344443430143421410333114430132343310),
       (8, 0o314341130214443120411234140432334140323441330341422230313333430),
       (8, 0o421313440133141210424121340433433240143114310243413420441243440),
       (8, 0o343411130443232440134323410423443340143124210321333430312243230),
       (8, 0o441313340143334410142331410333133430244132320213333420134314110),
       (8, 0o334112330232112320344344330144312410343114430312134430332433130),
       (8, 0o131344410132434310424331340134432210131444310334334330144341310),
       (8, 0o314314430144233110432434440313334330144122110134343410143334310),
       (8, 0o112321310333444130444332340114333410344244130331434430134334310),
       (8, 0o414323340331241130133344310423331340144223210213433420131434110),
       (8, 0o341134430424133440231331220232114320344311330344332430143314410),
       (8, 0o334241430131434310423144340234121220214443320311314130344414130),
       (8, 0o342341430424311440233412220124134310143433210411144440341113130),
       (8, 0o313244430442131140144433410234422420124414310334344230141344310),
       (8, 0o111434410344341130431321440133444310113331310434433140141243310),
       (8, 0o444132340133344410124134310414413240433334140312414330134343110),
       (8, 0o114144310414333140431444140313114330413431140244343120133413410),
       (8, 0o144411310131331410133444310342341330134133410431342340131434310),
       (8, 0o334311330111444310344314130341431430144144410331431430234144320),
       (6, 0o414330040114400110334004130430034340100344310),
       (8, 0o113344310424133140414313240133134110144414310144333410133114410),
       (8, 0o313314130114433110414243140434234140134144310434324340113424310),
       (8, 0o124343310444331240114334410314434130344434130133334410131344310),
       (8, 0o343134430344113430114223410343114130143314410444123440343213430),
       (8, 0o142312410414343440131232110344434330134131410322424330143344210),
       (8, 0o134412310312444330434344140134342310124144310322434230134434210),
       (8, 0o114433410233434120314244330131143110143344310433321440444413340),
       (8, 0o133144310432341340441343340244212420143431410144434410431423440),
       (8, 0o241313220113434410433321140433433340443143340133333410324243330),
       (8, 0o433113440112343310414433140432312140323134330343442230343333430),
       (8, 0o314114330134434110132244310441414340233142420324321330134443210),
       (8, 0o431412340411343340331341130244441320224131420322434230133444210),
       (8, 0o414443340433214140434114340133343310314424330113113110234134120),
       (8, 0o143434410414134440124333110141344210133314410434331340144333310),
       (8, 0o441312340134443410434431340133434310131144310142443310333341430),
       (8, 0o333134130441213340144433410143411410124324410334143230113344310),
       (8, 0o313434330314142130432433140123444310314312230114443110432344140),
       (8, 0o313124430344114130342313430124114410133212210244134320144113410),
       (8, 0o213431120434133140134443310144444310341314430331344430213441320),
       (8, 0o313414330324144130333443230114444310231113120334444330134441310),
       (8, 0o414113340231334120122244310341411230344132430413321440134444110)])
    (CycleCode.dead_cons dead103 <|
      CycleCode.dead_cons dead115 <|
      CycleCode.dead_cons dead143 <|
      CycleCode.dead_cons dead249 <|
      CycleCode.dead_cons dead298 <|
      CycleCode.dead_cons dead344 <|
      CycleCode.dead_cons dead471 <|
      CycleCode.dead_cons dead580 <|
      CycleCode.dead_cons dead609 <|
      CycleCode.dead_cons dead874 <|
      CycleCode.dead_cons dead879 <|
      CycleCode.dead_cons dead953 <|
      CycleCode.dead_cons dead1013 <|
      CycleCode.dead_cons dead1221 <|
      CycleCode.dead_cons dead1295 <|
      CycleCode.dead_cons dead1344 <|
      CycleCode.dead_cons dead1415 <|
      CycleCode.dead_cons dead1469 <|
      CycleCode.dead_cons dead1581 <|
      CycleCode.dead_cons dead1599 <|
      CycleCode.dead_cons dead1750 <|
      CycleCode.dead_cons dead1826 <|
      CycleCode.dead_cons dead1871 <|
      CycleCode.dead_cons dead1891 <|
      CycleCode.dead_cons dead1896 <|
      CycleCode.dead_cons dead1929 <|
      CycleCode.dead_cons dead1954 <|
      CycleCode.dead_cons dead1956 <|
      CycleCode.dead_cons dead1964 <|
      CycleCode.dead_cons dead1969 <|
      CycleCode.dead_cons dead1980 <|
      CycleCode.dead_cons dead1986 <|
      CycleCode.dead_cons dead2025 <|
      CycleCode.dead_cons dead2119 <|
      CycleCode.dead_cons dead2130 <|
      CycleCode.dead_cons dead2133 <|
      CycleCode.dead_cons dead2175 <|
      CycleCode.dead_cons dead2193 <|
      CycleCode.dead_cons dead2201 <|
      CycleCode.dead_cons dead2214 <|
      CycleCode.dead_cons dead2216 <|
      CycleCode.dead_cons dead2231 <|
      CycleCode.dead_cons dead2249 <|
      CycleCode.dead_cons dead2250 <|
      CycleCode.dead_cons dead2254 <|
      CycleCode.dead_cons dead2261 <|
      CycleCode.dead_cons dead2265 <|
      CycleCode.dead_cons dead2274 <|
      CycleCode.dead_cons dead2275 <|
      CycleCode.dead_cons dead2277 <|
      CycleCode.dead_cons dead2278 <|
      CycleCode.dead_cons dead2279 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S4N0.RA1891
