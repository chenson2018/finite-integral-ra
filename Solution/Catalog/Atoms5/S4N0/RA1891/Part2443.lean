/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S4N0.RA1891.Base
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part350
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part682
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part802
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part933
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1186
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1200
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1213
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1260
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1303
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1407
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1507
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1531
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1692
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1732
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1862
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1891
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1897
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1940
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2022
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2030
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2031
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2046
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2052
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2123
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2128
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2134
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2165
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2175
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2189
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2194
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2195
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2199
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2201
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2228
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2231
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2239
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2244
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2254
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2266
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2281
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2292
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2306
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2320
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2371
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2372
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2373
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2375
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2379
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2384
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2390
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2400
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2403
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2410
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2417
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2438
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2439
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2440
public import Solution.Theory.Chunks9

/-!
# The refutation of $1891_{3013}$, part 2443
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S4N0.RA1891

open Cslib.RelationAlgebra

/-- The lemmas of part 2443. -/
def lemmas2443 : List CycleCode.ChunkLemma :=
  [⟨8, 0o343444330141114410123343410344141230334413430234134320134414310, 0, 1, 3, 3,
    [0x00312748056, 0x11362758401, 0x21400082340, 0x30004165378, 0x40678016354, 0x20400082754,
    0x51300368240, 0x60500862304, 0x70423786140], [0, 1, 2, 2, 2, 2, 2, 2, 3, 4, 5, 0, 1, 6, 7, 6,
    7, 8, 5, 3, 4]⟩,
   ⟨8, 0o134332410114143310324344130341334230414314440332431130143434310, 0, 1, 4, 4,
    [0x80060341528, 0x91331048265, 0xa0785426701, 0xb1106452187, 0xc0106534182, 0xd0410482365,
    0xe1608624513, 0xf1628061453, 0x101785426013, 0x110404286135, 0x120434185026, 0x130638504126,
    0x140608265714, 0x150551804362, 0x161212064853, 0x170331408526, 0x180204162835,
    0x190230154826, 0x1a0561820453, 0x20100013086, 0x1b1454083162, 0x20300038162, 0x1c1350468213,
    0x1d0516802735], [0, 0, 1, 1, 2, 3, 4, 5, 5, 6, 6, 7, 7, 8, 8, 9, 9, 10, 10, 11, 11, 12, 13,
    13, 14, 15, 15, 16, 16, 17, 17, 18, 18, 19, 20, 20, 21, 21, 21, 22, 23]⟩,
   ⟨8, 0o431344440114123310443441140343134430413413440334243130143413310, 0, 1, 4, 3,
    [0x1e1023145708, 0x1f0354278301, 0x201403285147, 0x211372138540, 0x20100047082,
    0x220335718204, 0x21100010382, 0x21300048731, 0x231628573104, 0x241051074328, 0x250072560438,
    0x260047312058, 0x270250374826, 0x281150341287], [0, 1, 2, 3, 4, 5, 6, 6, 6, 7, 8, 4, 9, 10,
    11, 12, 13]⟩,
   ⟨8, 0o334414130433144340441314340233143420134111310434433340114114310, 0, 1, 3, 3,
    [0x160206127834, 0x21100004182, 0x81021470368, 0xc1112347086, 0x290253726801, 0x21200040862,
    0x121447083162, 0x151530817426, 0x2a0786231507, 0x2b0051620738, 0xe0618267304, 0x100783762104,
    0x1c0331728604, 0x181217026843, 0x1a1520861734, 0x90340178623, 0xd1401786423, 0x131648317062,
    0x171340718362, 0xf0668120734, 0x111417682043, 0x2c1517850264, 0x191241037862,
    0x1b0437184026], [0, 1, 2, 3, 4, 5, 5, 6, 7, 8, 2, 3, 6, 7, 2, 3, 9, 5, 5, 10, 11, 12, 13, 14,
    10, 11, 13, 14, 15, 16, 5, 17, 18, 15, 16, 17, 18, 19, 20, 21, 22, 23, 19, 20, 22, 23]⟩,
   ⟨8, 0o144314310114433410334344130412334340344144130314332430133434110, 0, 1, 4, 2,
    [0x2d0265041823, 0x2e1001723658, 0x2f0507813265, 0x300237106852, 0x310335178620,
    0x320783015672, 0x331780273456, 0x340502874365, 0x21400083542, 0x351001462738], [0, 1, 2, 3,
    4, 5, 6, 7, 8, 8, 4, 9]⟩,
   ⟨8, 0o141134310144434410113141410333214130143343310414313440334423130, 0, 1, 2, 2,
    [0x361165730182, 0x370125671380, 0x381013275068, 0x390007531268, 0x3a0000631458,
    0x3b0165412087, 0x3c0035610728, 0x3d1027450168, 0x3e0050362718, 0x3f1161504782,
    0x400140725186, 0x411003267518, 0x421160237581], [0, 1, 2, 3, 4, 4, 0, 5, 1, 2, 6, 3, 0, 2, 7,
    8, 9, 8, 10, 7, 11, 4, 4, 9, 12, 11, 10]⟩]

/-- The networks of the lemmas of part 2443 are well formed and occur in no representation. -/
theorem dead2443 : ∀ p ∈ lemmas2443.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunkW _
    (auts := auts)
    (prev :=
      [lemmas350.map (fun l => (l.n, l.code)),
       lemmas682.map (fun l => (l.n, l.code)),
       lemmas802.map (fun l => (l.n, l.code)),
       lemmas933.map (fun l => (l.n, l.code)),
       lemmas1186.map (fun l => (l.n, l.code)),
       lemmas1200.map (fun l => (l.n, l.code)),
       lemmas1213.map (fun l => (l.n, l.code)),
       lemmas1260.map (fun l => (l.n, l.code)),
       lemmas1303.map (fun l => (l.n, l.code)),
       lemmas1407.map (fun l => (l.n, l.code)),
       lemmas1507.map (fun l => (l.n, l.code)),
       lemmas1531.map (fun l => (l.n, l.code)),
       lemmas1692.map (fun l => (l.n, l.code)),
       lemmas1732.map (fun l => (l.n, l.code)),
       lemmas1862.map (fun l => (l.n, l.code)),
       lemmas1891.map (fun l => (l.n, l.code)),
       lemmas1897.map (fun l => (l.n, l.code)),
       lemmas1940.map (fun l => (l.n, l.code)),
       lemmas2022.map (fun l => (l.n, l.code)),
       lemmas2030.map (fun l => (l.n, l.code)),
       lemmas2031.map (fun l => (l.n, l.code)),
       lemmas2046.map (fun l => (l.n, l.code)),
       lemmas2052.map (fun l => (l.n, l.code)),
       lemmas2123.map (fun l => (l.n, l.code)),
       lemmas2128.map (fun l => (l.n, l.code)),
       lemmas2134.map (fun l => (l.n, l.code)),
       lemmas2165.map (fun l => (l.n, l.code)),
       lemmas2175.map (fun l => (l.n, l.code)),
       lemmas2189.map (fun l => (l.n, l.code)),
       lemmas2194.map (fun l => (l.n, l.code)),
       lemmas2195.map (fun l => (l.n, l.code)),
       lemmas2199.map (fun l => (l.n, l.code)),
       lemmas2201.map (fun l => (l.n, l.code)),
       lemmas2228.map (fun l => (l.n, l.code)),
       lemmas2231.map (fun l => (l.n, l.code)),
       lemmas2239.map (fun l => (l.n, l.code)),
       lemmas2244.map (fun l => (l.n, l.code)),
       lemmas2254.map (fun l => (l.n, l.code)),
       lemmas2266.map (fun l => (l.n, l.code)),
       lemmas2281.map (fun l => (l.n, l.code)),
       lemmas2292.map (fun l => (l.n, l.code)),
       lemmas2306.map (fun l => (l.n, l.code)),
       lemmas2320.map (fun l => (l.n, l.code)),
       lemmas2371.map (fun l => (l.n, l.code)),
       lemmas2372.map (fun l => (l.n, l.code)),
       lemmas2373.map (fun l => (l.n, l.code)),
       lemmas2375.map (fun l => (l.n, l.code)),
       lemmas2379.map (fun l => (l.n, l.code)),
       lemmas2384.map (fun l => (l.n, l.code)),
       lemmas2390.map (fun l => (l.n, l.code)),
       lemmas2400.map (fun l => (l.n, l.code)),
       lemmas2403.map (fun l => (l.n, l.code)),
       lemmas2410.map (fun l => (l.n, l.code)),
       lemmas2417.map (fun l => (l.n, l.code)),
       lemmas2438.map (fun l => (l.n, l.code)),
       lemmas2439.map (fun l => (l.n, l.code)),
       lemmas2440.map (fun l => (l.n, l.code))])
    (refs :=
      [(18, 29), (26, 4), (15, 5), (54, 22), (42, 20), (27, 0), (34, 22), (21, 31), (47, 26),
       (14, 14), (22, 23), (53, 8), (46, 11), (19, 16), (1, 11), (0, 12), (52, 18), (54, 0),
       (6, 31), (29, 22), (45, 24), (51, 7), (48, 20), (24, 1), (52, 1), (16, 19), (52, 2),
       (32, 31), (12, 22), (33, 17), (9, 22), (35, 9), (40, 3), (11, 17), (41, 4), (13, 13),
       (37, 27), (46, 30), (56, 9), (31, 10), (30, 9), (22, 22), (45, 23), (36, 31), (49, 27),
       (54, 18), (49, 24), (38, 22), (44, 20), (28, 1), (4, 11), (25, 24), (23, 26), (2, 9),
       (43, 4), (3, 23), (20, 8), (39, 31), (8, 15), (10, 24), (55, 17), (50, 5), (3, 22),
       (17, 19), (5, 25), (3, 24), (7, 17)])
    (imports :=
      [(8, 0o244313120441331440313434430111431110343133130443341440111343410),
       (8, 0o141333110341342430314431430313431130144334110133443410112344310),
       (5, 0o114400010434000140430004340100044310),
       (8, 0o114443310441334140133434410113341310241433120413343440134331110),
       (8, 0o434344340333114330144414310133433410114414310234143120134144310),
       (6, 0o134430010413300340144004110340043430100334410),
       (6, 0o414330040114400110334004130430034340100344310),
       (8, 0o341124330441334440134331410334311330144234310414334440134334110),
       (8, 0o341411330431434440312411330134141110334142330411344340134114110),
       (8, 0o134133210113434310434434140131413310144344310133341410124344310),
       (8, 0o131314410341343330414311440133331110134134310424433340143134210),
       (8, 0o443413340111341410431333140341441330414131440323431130131344210),
       (8, 0o344314330141431410233144420311431330144143110434311440131444310),
       (8, 0o114314310343434130443134440113333410414143140424313140134334210),
       (8, 0o344431330411134440111334110334341130414311340421334140134334210),
       (8, 0o141433310343144430414331440311343130141314110443431440234331420),
       (8, 0o131433410431342340314141330144341110433334440133414310142433310),
       (8, 0o334314430441133340113444410343331130441113440134343410243431320),
       (8, 0o311244430113341110431341140143323310441431440334433430141431310),
       (8, 0o124314410341433230433414440313331330141143110344343430143131410),
       (8, 0o433441340331143330143343310114141410333413130241434320133413410),
       (8, 0o314321430411143140441334140343331430314211430441433140143334410),
       (8, 0o413134140413433140443333140111313410344343130414331440213334120),
       (8, 0o134124410114334310343414130443314440333233430414343340144133110),
       (8, 0o313344430114133110434133140134134310344414330314314430243314120),
       (8, 0o412334440143433110314342430334133130141344310334334430143411310),
       (8, 0o431311440431131340344131330344431430344114430331314430241344320),
       (8, 0o434241340434113340331444330434424340133411310341144330133443410),
       (8, 0o341134230443413440113141410413313140334343130434113340123434310),
       (8, 0o441321340331141430441331340344431430344211430331434430231344320),
       (8, 0o343434130143441410433143440311143330431343140344411330311411430),
       (8, 0o433144440412313340414333140134412110143434310314134430143343110),
       (8, 0o443311340313144430144333110142433410334114430431432340134344310),
       (8, 0o334141330431434340143414310134411410133443310331344330134143310),
       (8, 0o431143340343344330414411440331313130144434310343441430134134410),
       (8, 0o143344310113433410433333140433133340144443310144333410133314410),
       (8, 0o334334430134144310314434330143134110433314440334443330144313310),
       (8, 0o434413340313444330144414110314343430134144110313444330134134110),
       (8, 0o133414210344431330143413410314344430334143130444344340121134410),
       (8, 0o443413140341433430331443430134441310241141320433344440113441310),
       (8, 0o333341430411433340413443140432131140443443340331342430143413310),
       (8, 0o431411340413143340134141110143443310144114410331413430133444310),
       (8, 0o441313440134443410141311310344434430314141430133434110143144310),
       (8, 0o341134430441433440143311410311411430143343110444331440143143410),
       (8, 0o344133430141143410143434410113311410431313140143443310443331440),
       (8, 0o131334410433143340314141330231433120234314320114411310343444130),
       (8, 0o141343310343442430141331410433133440341441330113433410232311120),
       (8, 0o341413430443114440211321420433343140343111330443133440144233410),
       (8, 0o344413330431441440132334310344141330114142410223434120431314240),
       (8, 0o343143430341144430423313440111311210334413130433431340144134310),
       (8, 0o142134310443433440143312410334313430144343310144334410133134410),
       (8, 0o341114430143434410141331410433113440343141330414333440144313110),
       (8, 0o143343410311344430411333140431431140413431340433431140144343310),
       (8, 0o144143310244332420113334410313414130144433110413333440132344110),
       (8, 0o113341310313124130143243110432133440421413340231222220134411310),
       (8, 0o343411130141124410134243410412341340423114140231222220214433320),
       (8, 0o333144230111432310441313140341211430313441430324331130122123210),
       (8, 0o343314230414312440113143110414234140432133140414114340222422120),
       (6, 0o434120040431200340312004330120011110100222210),
       (8, 0o143442110113424410332213130432443340113442310232222120114143310),
       (8, 0o144311210114434410341424130344234430312141430311344130124222110),
       (8, 0o444133240134312410124314310311214230432334140423131340122122210),
       (8, 0o411341240341332130411411440413231140342431130421343440222122220),
       (8, 0o413311340144323110313243430242134120124133410241222220233414420),
       (8, 0o213133420314324130344213130342414430121334410233222220144141310),
       (8, 0o413434240131132110344323330114241410332314130124334310222222220),
       (8, 0o333112430144324310144233410112314410313134130212222120244333120)])
    (CycleCode.dead_cons dead350 <|
      CycleCode.dead_cons dead682 <|
      CycleCode.dead_cons dead802 <|
      CycleCode.dead_cons dead933 <|
      CycleCode.dead_cons dead1186 <|
      CycleCode.dead_cons dead1200 <|
      CycleCode.dead_cons dead1213 <|
      CycleCode.dead_cons dead1260 <|
      CycleCode.dead_cons dead1303 <|
      CycleCode.dead_cons dead1407 <|
      CycleCode.dead_cons dead1507 <|
      CycleCode.dead_cons dead1531 <|
      CycleCode.dead_cons dead1692 <|
      CycleCode.dead_cons dead1732 <|
      CycleCode.dead_cons dead1862 <|
      CycleCode.dead_cons dead1891 <|
      CycleCode.dead_cons dead1897 <|
      CycleCode.dead_cons dead1940 <|
      CycleCode.dead_cons dead2022 <|
      CycleCode.dead_cons dead2030 <|
      CycleCode.dead_cons dead2031 <|
      CycleCode.dead_cons dead2046 <|
      CycleCode.dead_cons dead2052 <|
      CycleCode.dead_cons dead2123 <|
      CycleCode.dead_cons dead2128 <|
      CycleCode.dead_cons dead2134 <|
      CycleCode.dead_cons dead2165 <|
      CycleCode.dead_cons dead2175 <|
      CycleCode.dead_cons dead2189 <|
      CycleCode.dead_cons dead2194 <|
      CycleCode.dead_cons dead2195 <|
      CycleCode.dead_cons dead2199 <|
      CycleCode.dead_cons dead2201 <|
      CycleCode.dead_cons dead2228 <|
      CycleCode.dead_cons dead2231 <|
      CycleCode.dead_cons dead2239 <|
      CycleCode.dead_cons dead2244 <|
      CycleCode.dead_cons dead2254 <|
      CycleCode.dead_cons dead2266 <|
      CycleCode.dead_cons dead2281 <|
      CycleCode.dead_cons dead2292 <|
      CycleCode.dead_cons dead2306 <|
      CycleCode.dead_cons dead2320 <|
      CycleCode.dead_cons dead2371 <|
      CycleCode.dead_cons dead2372 <|
      CycleCode.dead_cons dead2373 <|
      CycleCode.dead_cons dead2375 <|
      CycleCode.dead_cons dead2379 <|
      CycleCode.dead_cons dead2384 <|
      CycleCode.dead_cons dead2390 <|
      CycleCode.dead_cons dead2400 <|
      CycleCode.dead_cons dead2403 <|
      CycleCode.dead_cons dead2410 <|
      CycleCode.dead_cons dead2417 <|
      CycleCode.dead_cons dead2438 <|
      CycleCode.dead_cons dead2439 <|
      CycleCode.dead_cons dead2440 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S4N0.RA1891
