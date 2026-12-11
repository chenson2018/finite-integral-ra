/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S4N0.RA1891.Base
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part120
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part916
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part924
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1251
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1258
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1301
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1514
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1703
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1746
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1891
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1936
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1939
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1969
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1990
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1994
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1999
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2077
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2088
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2090
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2161
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2163
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2175
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2177
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2184
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2190
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2212
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2290
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2295
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2296
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2307
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2337
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2351
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2372
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2390
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2394
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2406
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2442
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2444
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2446
public import Solution.Theory.Chunks9

/-!
# The refutation of $1891_{3013}$, part 2449
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S4N0.RA1891

open Cslib.RelationAlgebra

/-- The lemmas of part 2449. -/
def lemmas2449 : List CycleCode.ChunkLemma :=
  [⟨8, 0o413344340131334110241423320144431410114431410234344120134244310, 0, 1, 3, 3,
    [0x01100417680, 0x10471384605, 0x20062057148, 0x31410785643, 0x40103574682, 0x51678546201,
    0x61035601748, 0x71628763510, 0x81165371084, 0x91330148657, 0xa0164012387], [0, 1, 2, 3, 4, 5,
    0, 6, 7, 8, 9, 10, 0, 1, 0, 6]⟩,
   ⟨8, 0o144311310344433430341114430333334430111141310441313140233131420, 0, 1, 4, 2,
    [0xb0003741568, 0xc1130547186, 0xd0075631048, 0xe0357418630, 0xf1471486203, 0x101200067850,
    0x110036705148, 0x120135701486, 0x131476482103, 0x140648736150, 0x151313468705,
    0x160567814305, 0x171150731684, 0x180434687105, 0x191516875340, 0x1a1273516840,
    0x1b0521806743, 0x1c1034710568, 0x1d1003671548, 0x1e0658763140, 0x1f0207136845,
    0x201006173248, 0x211467481503, 0x220123017684, 0x230787260154], [0, 1, 2, 3, 4, 5, 6, 7, 8,
    9, 10, 11, 5, 12, 13, 14, 15, 16, 17, 18, 0, 19, 1, 20, 2, 21, 22, 3, 5, 6, 23, 24, 7]⟩,
   ⟨8, 0o111434410431341140413311340243441120132333410434433340141142310, 0, 1, 3, 3,
    [0x240400287410, 0x101100005182, 0x251781562347, 0x260140617582, 0x271207123854,
    0x281781407562, 0x290420183647, 0x2a0435280174, 0x2b0052017648, 0x2c0002516748,
    0x2d0221304857, 0x2e1532804176], [0, 0, 0, 0, 0, 1, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 10, 10, 11,
    9]⟩]

/-- The networks of the lemmas of part 2449 are well formed and occur in no representation. -/
theorem dead2449 : ∀ p ∈ lemmas2449.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunkW _
    (auts := auts)
    (prev :=
      [lemmas120.map (fun l => (l.n, l.code)),
       lemmas916.map (fun l => (l.n, l.code)),
       lemmas924.map (fun l => (l.n, l.code)),
       lemmas1251.map (fun l => (l.n, l.code)),
       lemmas1258.map (fun l => (l.n, l.code)),
       lemmas1301.map (fun l => (l.n, l.code)),
       lemmas1514.map (fun l => (l.n, l.code)),
       lemmas1703.map (fun l => (l.n, l.code)),
       lemmas1746.map (fun l => (l.n, l.code)),
       lemmas1891.map (fun l => (l.n, l.code)),
       lemmas1936.map (fun l => (l.n, l.code)),
       lemmas1939.map (fun l => (l.n, l.code)),
       lemmas1969.map (fun l => (l.n, l.code)),
       lemmas1990.map (fun l => (l.n, l.code)),
       lemmas1994.map (fun l => (l.n, l.code)),
       lemmas1999.map (fun l => (l.n, l.code)),
       lemmas2077.map (fun l => (l.n, l.code)),
       lemmas2088.map (fun l => (l.n, l.code)),
       lemmas2090.map (fun l => (l.n, l.code)),
       lemmas2161.map (fun l => (l.n, l.code)),
       lemmas2163.map (fun l => (l.n, l.code)),
       lemmas2175.map (fun l => (l.n, l.code)),
       lemmas2177.map (fun l => (l.n, l.code)),
       lemmas2184.map (fun l => (l.n, l.code)),
       lemmas2190.map (fun l => (l.n, l.code)),
       lemmas2212.map (fun l => (l.n, l.code)),
       lemmas2290.map (fun l => (l.n, l.code)),
       lemmas2295.map (fun l => (l.n, l.code)),
       lemmas2296.map (fun l => (l.n, l.code)),
       lemmas2307.map (fun l => (l.n, l.code)),
       lemmas2337.map (fun l => (l.n, l.code)),
       lemmas2351.map (fun l => (l.n, l.code)),
       lemmas2372.map (fun l => (l.n, l.code)),
       lemmas2390.map (fun l => (l.n, l.code)),
       lemmas2394.map (fun l => (l.n, l.code)),
       lemmas2406.map (fun l => (l.n, l.code)),
       lemmas2442.map (fun l => (l.n, l.code)),
       lemmas2444.map (fun l => (l.n, l.code)),
       lemmas2446.map (fun l => (l.n, l.code))])
    (refs :=
      [(28, 0), (16, 27), (25, 8), (6, 18), (33, 26), (37, 29), (25, 12), (20, 7), (26, 29),
       (23, 14), (30, 31), (2, 1), (2, 2), (3, 7), (34, 25), (12, 13), (9, 5), (4, 14), (31, 23),
       (22, 9), (27, 15), (13, 9), (32, 10), (4, 17), (29, 1), (11, 13), (10, 10), (2, 8), (5, 8),
       (38, 7), (36, 8), (11, 14), (2, 14), (19, 14), (2, 15), (1, 28), (21, 0), (38, 8), (0, 22),
       (7, 29), (35, 18), (14, 16), (15, 19), (24, 19), (8, 9), (17, 3), (18, 22)])
    (imports :=
      [(6, 0o344130030344100430314004430130014110400314340),
       (8, 0o434343140134314310311444330113334110342431130413143440214432120),
       (8, 0o341433430314241430231431120142344310431321440433442340141331310),
       (8, 0o134343110442333340113444410414432140123433110413344240113443110),
       (8, 0o423443340431131240121313310344441230334411430133334310131144310),
       (8, 0o114334310443144140211234420433333140434311340424423340134334210),
       (8, 0o313141330123124110343413230143413410334413430431243340134144310),
       (8, 0o134112410133444310341344330114313410313141130322434130144433210),
       (8, 0o113431410313242130413313140341443130143323410431431440442143340),
       (8, 0o311313430134324110344331330442434440143134410133232410144343310),
       (8, 0o343314430444133440134333410213434320114114110434333140143344310),
       (8, 0o133213410331442330414133340334121130132144310343414330142312410),
       (8, 0o134412310144234310431344440344344330141121410242334420134431410),
       (8, 0o413134440341133130433413440113311310232313120344343330143132410),
       (8, 0o431234140414133340314331130231224120144314310434331440113324310),
       (8, 0o133114410424321340134443210413314340343134130314243430141433110),
       (5, 0o114400010434000140430004340100044310),
       (8, 0o431413440133341310341441330123443410133131210323443330141443210),
       (8, 0o431134440411323340314411130234311120323334330344244230143133410),
       (8, 0o133114410343443330444443440123313410331144230214443320143431110),
       (8, 0o143433310311214430311433130414141140333321130123144310134313210),
       (8, 0o144212110431413440313444330114421110331143130432144340113441310),
       (8, 0o113443310414334140211423120312144130333431130143342310134213410),
       (8, 0o133144410412434340411333140131412110424441340134331210144344310),
       (8, 0o341311430414333440113331110324434130134133210211334320143344110),
       (8, 0o421114240114334210411431140343414130341131430414343440424341140),
       (8, 0o431133440313141330141411110424213440134311210433444340441124340),
       (8, 0o424413140223131220414314240333143130144114310433333440311114330),
       (8, 0o441133140344434430143141410214214420143343110433314440114423310),
       (8, 0o144214310341342430144314410133421410142134310414433440132142110),
       (8, 0o143413110312234430131433110434342340131121310323344330314331230),
       (8, 0o321343130131444210132311310433431340143442310113433410314143130),
       (8, 0o424134340413331240113424110413413140143333110424343440131243210),
       (8, 0o131444310331344330144441310213341420121434110134443210134431310),
       (8, 0o144142310113443410233434120132313310134443310142442310333334430),
       (8, 0o421421340113144210444131140333443430213214320131413110334343330),
       (6, 0o134430010413300340144004110340043430100334410),
       (8, 0o411123340433443140341311330414113440134241110233434320133114310),
       (8, 0o433144440114133310414333140433414140143414310134333410143343310),
       (8, 0o314241330343311130344444430114323410212434120131144110331432330),
       (8, 0o434321140413433340313434130311433130114243110341341130413344440),
       (8, 0o341134330132144410334341330244112320124314410314434230134414110),
       (8, 0o112234210321314130134342210334421330144334310434134440124444310),
       (8, 0o313144430343344130141433410443313440113431410334443130144333310),
       (8, 0o311144330343344130341441430443313440133431410144443310134433410),
       (8, 0o413443340313334130222143120431443240141432310143311410134441410),
       (8, 0o122243110343344230414312440313123130414434140333433130114114310)])
    (CycleCode.dead_cons dead120 <|
      CycleCode.dead_cons dead916 <|
      CycleCode.dead_cons dead924 <|
      CycleCode.dead_cons dead1251 <|
      CycleCode.dead_cons dead1258 <|
      CycleCode.dead_cons dead1301 <|
      CycleCode.dead_cons dead1514 <|
      CycleCode.dead_cons dead1703 <|
      CycleCode.dead_cons dead1746 <|
      CycleCode.dead_cons dead1891 <|
      CycleCode.dead_cons dead1936 <|
      CycleCode.dead_cons dead1939 <|
      CycleCode.dead_cons dead1969 <|
      CycleCode.dead_cons dead1990 <|
      CycleCode.dead_cons dead1994 <|
      CycleCode.dead_cons dead1999 <|
      CycleCode.dead_cons dead2077 <|
      CycleCode.dead_cons dead2088 <|
      CycleCode.dead_cons dead2090 <|
      CycleCode.dead_cons dead2161 <|
      CycleCode.dead_cons dead2163 <|
      CycleCode.dead_cons dead2175 <|
      CycleCode.dead_cons dead2177 <|
      CycleCode.dead_cons dead2184 <|
      CycleCode.dead_cons dead2190 <|
      CycleCode.dead_cons dead2212 <|
      CycleCode.dead_cons dead2290 <|
      CycleCode.dead_cons dead2295 <|
      CycleCode.dead_cons dead2296 <|
      CycleCode.dead_cons dead2307 <|
      CycleCode.dead_cons dead2337 <|
      CycleCode.dead_cons dead2351 <|
      CycleCode.dead_cons dead2372 <|
      CycleCode.dead_cons dead2390 <|
      CycleCode.dead_cons dead2394 <|
      CycleCode.dead_cons dead2406 <|
      CycleCode.dead_cons dead2442 <|
      CycleCode.dead_cons dead2444 <|
      CycleCode.dead_cons dead2446 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S4N0.RA1891
