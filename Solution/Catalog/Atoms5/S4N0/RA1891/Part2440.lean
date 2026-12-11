/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S4N0.RA1891.Base
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part539
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part564
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part664
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part834
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part908
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1177
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1303
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1583
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1600
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1779
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1846
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1848
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1865
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1891
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1946
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1954
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2034
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2053
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2072
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2106
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2108
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2125
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2130
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2175
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2193
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2201
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2231
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2261
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2287
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2296
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2316
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2323
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2346
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2371
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2379
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2390
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2399
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2407
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2414
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2428
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2432
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2434
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2436
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2437
public import Solution.Theory.Chunks9

/-!
# The refutation of $1891_{3013}$, part 2440
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S4N0.RA1891

open Cslib.RelationAlgebra

/-- The lemmas of part 2440. -/
def lemmas2440 : List CycleCode.ChunkLemma :=
  [⟨8, 0o413413440443133140112443410411343140241112120243341420143431410, 0, 1, 3, 4,
    [0x00331648057, 0x10200057810], [0, 1]⟩,
   ⟨8, 0o433324340313134330423413140133433210241213320414343440434141140, 0, 1, 1, 3,
    [0x00786127405], [0]⟩,
   ⟨8, 0o311314330332444130423411340141432210144143410334441430134144310, 0, 1, 4, 3,
    [0x20200726810, 0x31200317820, 0x40012507368, 0x50114702586, 0x61560815327, 0x10100001586,
    0x71570851632, 0x81210362875, 0x20100740186, 0x90784162705, 0xa1147215086, 0xb0137210586,
    0xc0220751836, 0xd1210576823], [0, 1, 0, 0, 1, 0, 0, 2, 3, 4, 5, 5, 5, 6, 7, 2, 8, 9, 10, 8,
    5, 5, 5, 11, 12, 13, 11, 12, 8, 9, 8]⟩,
   ⟨8, 0o413413340143214110133433410324143330244123220443144440134314410, 0, 1, 4, 3,
    [0x40017405238, 0xe1043756218, 0x50116507483, 0x20100560183, 0xf1221570863, 0x100446380127,
    0xa1165714083, 0x10100001483, 0x61530814275, 0x71550841327, 0x81210237854, 0x20200573810,
    0xb0125710483, 0x111536801572, 0xd1210453872, 0x31200215870, 0xc0270541823], [0, 0, 0, 1, 2,
    3, 4, 5, 6, 5, 3, 7, 7, 7, 7, 7, 7, 7, 7, 8, 8, 9, 10, 10, 11, 12, 11, 12, 3, 3, 13, 11, 14,
    3, 3, 15, 16, 15, 16]⟩,
   ⟨8, 0o144234310421432440143344210143421410112343410414333140332442130, 0, 1, 4, 4,
    [0x120067412508, 0x131785041276, 0x140134152087], [0, 1, 2]⟩,
   ⟨8, 0o433441340313234330213243120313443130143423110241323420434443440, 0, 1, 3, 3,
    [0x121053407618, 0x150431085746], [0, 1, 0]⟩,
   ⟨8, 0o344423330334241430212434320124144110133222210213444320131313110, 0, 1, 1, 3,
    [0x160300168402, 0x160300148602, 0x171313708562, 0x180787315062, 0x190530826715], [0, 0, 1, 1,
    2, 0, 0, 0, 0, 3, 4, 1, 1, 1, 1]⟩,
   ⟨8, 0o433314440431123340441433340143131410334111430134243310143314310, 0, 1, 3, 3,
    [0x31100715380, 0x1a1060315478, 0x11100012083, 0x1b1350718634, 0x1c0013470258, 0x1d1257062843,
    0x1e0161403785, 0x1f0172560384, 0x201327108543, 0x210117463085], [0, 1, 2, 2, 3, 4, 5, 6, 7,
    8, 9, 8]⟩,
   ⟨8, 0o133434410131431310144333310414341440333344130414334340141333110, 0, 1, 4, 3,
    [0x11200054810, 0x220783201745, 0x231300758401, 0x240225743810, 0x251781703245,
    0x260783107254, 0x271145027183, 0x11100020483, 0x280780217654], [0, 0, 1, 1, 2, 3, 4, 5, 0, 0,
    6, 7, 7, 2, 8, 0, 0, 0]⟩,
   ⟨8, 0o133414210344431330143413410314344430334143130444344340121134410, 0, 1, 3, 3,
    [0x291506817342, 0x2a1401385476, 0x10400086354, 0x2b1326738410, 0x2c0401683742, 0x11400084310,
    0x11100024783, 0x241456381024, 0x2d0307368124, 0x2e0104102387, 0x2f1628310647, 0x301024710368,
    0x311330168742, 0x321413687024], [0, 1, 2, 3, 4, 5, 5, 5, 6, 2, 7, 5, 5, 8, 9, 1, 9, 2, 10,
    11, 12, 13, 12]⟩,
   ⟨8, 0o431334140413331340144331110143433410244334420414333440111344110, 0, 1, 3, 4,
    [0x11300058410, 0x230200120854, 0x10200034810, 0x20500853410, 0x330557864013, 0x230200534810,
    0x341678156420], [0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 0,
    0, 0, 0, 1, 3, 3, 3, 3, 4, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 4, 0, 0, 0, 0, 5, 2, 2, 2, 2, 2,
    0, 0, 0, 0, 6, 3, 3, 3, 3, 4]⟩]

/-- The networks of the lemmas of part 2440 are well formed and occur in no representation. -/
theorem dead2440 : ∀ p ∈ lemmas2440.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunkW _
    (auts := auts)
    (prev :=
      [lemmas539.map (fun l => (l.n, l.code)),
       lemmas564.map (fun l => (l.n, l.code)),
       lemmas664.map (fun l => (l.n, l.code)),
       lemmas834.map (fun l => (l.n, l.code)),
       lemmas908.map (fun l => (l.n, l.code)),
       lemmas1177.map (fun l => (l.n, l.code)),
       lemmas1303.map (fun l => (l.n, l.code)),
       lemmas1583.map (fun l => (l.n, l.code)),
       lemmas1600.map (fun l => (l.n, l.code)),
       lemmas1779.map (fun l => (l.n, l.code)),
       lemmas1846.map (fun l => (l.n, l.code)),
       lemmas1848.map (fun l => (l.n, l.code)),
       lemmas1865.map (fun l => (l.n, l.code)),
       lemmas1891.map (fun l => (l.n, l.code)),
       lemmas1946.map (fun l => (l.n, l.code)),
       lemmas1954.map (fun l => (l.n, l.code)),
       lemmas2034.map (fun l => (l.n, l.code)),
       lemmas2053.map (fun l => (l.n, l.code)),
       lemmas2072.map (fun l => (l.n, l.code)),
       lemmas2106.map (fun l => (l.n, l.code)),
       lemmas2108.map (fun l => (l.n, l.code)),
       lemmas2125.map (fun l => (l.n, l.code)),
       lemmas2130.map (fun l => (l.n, l.code)),
       lemmas2175.map (fun l => (l.n, l.code)),
       lemmas2193.map (fun l => (l.n, l.code)),
       lemmas2201.map (fun l => (l.n, l.code)),
       lemmas2231.map (fun l => (l.n, l.code)),
       lemmas2261.map (fun l => (l.n, l.code)),
       lemmas2287.map (fun l => (l.n, l.code)),
       lemmas2296.map (fun l => (l.n, l.code)),
       lemmas2316.map (fun l => (l.n, l.code)),
       lemmas2323.map (fun l => (l.n, l.code)),
       lemmas2346.map (fun l => (l.n, l.code)),
       lemmas2371.map (fun l => (l.n, l.code)),
       lemmas2379.map (fun l => (l.n, l.code)),
       lemmas2390.map (fun l => (l.n, l.code)),
       lemmas2399.map (fun l => (l.n, l.code)),
       lemmas2407.map (fun l => (l.n, l.code)),
       lemmas2414.map (fun l => (l.n, l.code)),
       lemmas2428.map (fun l => (l.n, l.code)),
       lemmas2432.map (fun l => (l.n, l.code)),
       lemmas2434.map (fun l => (l.n, l.code)),
       lemmas2436.map (fun l => (l.n, l.code)),
       lemmas2437.map (fun l => (l.n, l.code))])
    (refs :=
      [(43, 10), (13, 5), (23, 0), (29, 0), (10, 30), (7, 10), (21, 15), (41, 29), (18, 0),
       (5, 4), (3, 18), (27, 21), (40, 19), (19, 5), (3, 20), (0, 6), (3, 21), (1, 23), (43, 13),
       (32, 18), (9, 1), (24, 19), (6, 15), (34, 12), (43, 15), (33, 5), (30, 5), (36, 27),
       (11, 20), (8, 14), (38, 5), (31, 13), (2, 23), (43, 17), (12, 7), (26, 22), (42, 26),
       (4, 17), (15, 27), (22, 1), (17, 21), (20, 21), (39, 13), (36, 16), (37, 5), (14, 9),
       (16, 14), (35, 25), (28, 22), (37, 17), (25, 14), (35, 27), (43, 5)])
    (imports :=
      [(8, 0o434111440314143330443444140231314420333113330441441340143433410),
       (5, 0o114400010434000140430004340100044310),
       (6, 0o134430010413300340144004110340043430100334410),
       (6, 0o344130030344100430314004430130014110400314340),
       (8, 0o341444330331144430112311310344441130333412430214434320134143110),
       (8, 0o141343410144423410311431430314434130344441130133244410143344310),
       (8, 0o343423430311344430411333140334341130241231320143434410144331410),
       (8, 0o411344140311334130344131130342431430334434430234312320114344310),
       (8, 0o133443310334341330211423320344444130314431430333444130131244310),
       (8, 0o331414330134144310434141340434344340133114310314414330134433110),
       (8, 0o131334410131444310444331340314331430144344110334434430144334310),
       (8, 0o314423230143143110333444430143443310144213410133443410123444310),
       (8, 0o313341430311444130144333110412331440344444130331432430244334320),
       (8, 0o133344310143343310144423410431433440132434310344441330133242410),
       (8, 0o441323140344231430131431410143334310211221420313343130411331140),
       (8, 0o341312230341413430141141410433331440333141330412113340423433140),
       (8, 0o433142340314124330144243110431414440143414310432221440134443310),
       (8, 0o413343240431132140341343330144331410343411430143334410122433410),
       (8, 0o123442110443433240341433430433443440311441330412343140413341140),
       (8, 0o431311340314433330341421130433234440334141330431343340133224310),
       (8, 0o114124210314414130343444130343414430123243410434143240124443310),
       (8, 0o434143340432133340343444330114412410323413130343344230133443410),
       (6, 0o434120040431200340312004330120011110100222210),
       (8, 0o441433240341131430413421440141141110332313430423341340221212220),
       (8, 0o123114210434332240313413330414214140332133130114344310222122120),
       (8, 0o321443130111313210241341120222241420343431230343132430413423440),
       (8, 0o412343240314134130431412140343434330343411430423343440124143210),
       (8, 0o443133340314431430313443130424414140131343210143344310131441410),
       (8, 0o334114330134344310314414330413314140333134130144443310134133410),
       (8, 0o443113340331344430444133340114111410334134130133414310134314310),
       (8, 0o233142420313434330113143110443313140344443430132313410144434310),
       (8, 0o134434310113344310434144140312343330431334140414412340134431110),
       (8, 0o114313410331444130143444310441331440123143410333441230144433310),
       (8, 0o432313440343433330311242430131433110444141340333321430143444310),
       (8, 0o114313410333444130143144310143333410443143440333413430144433310),
       (6, 0o414330040114400110334004130430034340100344310),
       (8, 0o431314140314133330343441130444334440133113410344344330113433410),
       (8, 0o413113340314334130334443130414414340433134140133344310134443310),
       (8, 0o134314410334344330144344310413334440333134130414433340144433110),
       (8, 0o141431310434433440131341310434444340313341330441334140133443410),
       (8, 0o433144440114133310434413140433414340133414310134343310143143310),
       (8, 0o141234310141333410441311440343321430341331430444333440133131410),
       (7, 0o443334040134330410134203310144034310430334440104324310),
       (8, 0o314113330131341110344324330344311430344134430343434430131234410),
       (8, 0o113423410333444130241443320434143440433241340313444330144413110),
       (8, 0o241314320413413440413331140134433110344143330444134440133344410),
       (7, 0o431343040143340310443201440341033430140433410103421410),
       (8, 0o343331130344211430433433440143334310142323410311143430411332140),
       (8, 0o113343310434433140323143330144434210314443430333314130133444310),
       (8, 0o343334430114243410443333140213334420133323110414433340143333110),
       (8, 0o444313340333344430211334320443333140214131420343433130134334410),
       (8, 0o344133430141143410143434410113311410431313140143443310443331440),
       (8, 0o134314110331444330444314340313431430141144110334433430114141310)])
    (CycleCode.dead_cons dead539 <|
      CycleCode.dead_cons dead564 <|
      CycleCode.dead_cons dead664 <|
      CycleCode.dead_cons dead834 <|
      CycleCode.dead_cons dead908 <|
      CycleCode.dead_cons dead1177 <|
      CycleCode.dead_cons dead1303 <|
      CycleCode.dead_cons dead1583 <|
      CycleCode.dead_cons dead1600 <|
      CycleCode.dead_cons dead1779 <|
      CycleCode.dead_cons dead1846 <|
      CycleCode.dead_cons dead1848 <|
      CycleCode.dead_cons dead1865 <|
      CycleCode.dead_cons dead1891 <|
      CycleCode.dead_cons dead1946 <|
      CycleCode.dead_cons dead1954 <|
      CycleCode.dead_cons dead2034 <|
      CycleCode.dead_cons dead2053 <|
      CycleCode.dead_cons dead2072 <|
      CycleCode.dead_cons dead2106 <|
      CycleCode.dead_cons dead2108 <|
      CycleCode.dead_cons dead2125 <|
      CycleCode.dead_cons dead2130 <|
      CycleCode.dead_cons dead2175 <|
      CycleCode.dead_cons dead2193 <|
      CycleCode.dead_cons dead2201 <|
      CycleCode.dead_cons dead2231 <|
      CycleCode.dead_cons dead2261 <|
      CycleCode.dead_cons dead2287 <|
      CycleCode.dead_cons dead2296 <|
      CycleCode.dead_cons dead2316 <|
      CycleCode.dead_cons dead2323 <|
      CycleCode.dead_cons dead2346 <|
      CycleCode.dead_cons dead2371 <|
      CycleCode.dead_cons dead2379 <|
      CycleCode.dead_cons dead2390 <|
      CycleCode.dead_cons dead2399 <|
      CycleCode.dead_cons dead2407 <|
      CycleCode.dead_cons dead2414 <|
      CycleCode.dead_cons dead2428 <|
      CycleCode.dead_cons dead2432 <|
      CycleCode.dead_cons dead2434 <|
      CycleCode.dead_cons dead2436 <|
      CycleCode.dead_cons dead2437 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S4N0.RA1891
