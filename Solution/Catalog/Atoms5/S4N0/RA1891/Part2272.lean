/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S4N0.RA1891.Base
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part76
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part147
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part148
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part479
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part563
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part613
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part801
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part964
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1110
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1157
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1285
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1302
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1310
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1474
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1481
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1505
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1588
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1706
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1714
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1720
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1722
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1787
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1841
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1891
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2011
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2018
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2055
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2065
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2175
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2218
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2231
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2241
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2246
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2252
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2257
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2258
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2259
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2262
public import Solution.Theory.Chunks9

/-!
# The refutation of $1891_{3013}$, part 2272
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S4N0.RA1891

open Cslib.RelationAlgebra

/-- The lemmas of part 2272. -/
def lemmas2272 : List CycleCode.ChunkLemma :=
  [⟨8, 0o334143130443411340331434430433113340344441330113143410311314130, 0, 1, 1, 4,
    [0x00272543816, 0x10107436185, 0x20152617384, 0x30031247568], [0, 1, 2, 3]⟩,
   ⟨8, 0o324343330112344210414234140334332130141434310443424440134331410, 0, 1, 4, 3,
    [0x41357068421, 0x21628641037, 0x51100030584, 0x60546857210, 0x50300068410, 0x70224567801,
    0x81200467801], [0, 1, 2, 3, 4, 5, 6, 4, 4, 4, 4]⟩,
   ⟨8, 0o231143420344131330443411440341314430334413430433341340441134340, 0, 1, 3, 3,
    [0x91023415078, 0xa0230752841, 0x50200037850, 0xb0503850714, 0xc0300358014, 0xd1638124750,
    0xe0618524073, 0xf0330278541, 0x100001264358, 0x111427384105, 0x121413284750], [0, 0, 1, 1, 2,
    3, 3, 2, 4, 5, 6, 7, 8, 8, 9, 10]⟩,
   ⟨8, 0o324143330331144230411334340134411110331411330433434340134341310, 0, 1, 4, 3,
    [0x130441082657, 0x140160521784, 0x51200052810, 0x81500865210, 0x151015267048, 0x160116250784,
    0x50300068210, 0x80200254810, 0x170501824675], [0, 1, 0, 1, 2, 2, 2, 2, 3, 3, 4, 5, 2, 2, 2,
    2, 3, 3, 4, 5, 6, 7, 6, 8, 6, 6]⟩,
   ⟨8, 0o134144310314444330343444130411414440122443110334441230134442310, 0, 1, 4, 3,
    [0x50300068710, 0x181426781045, 0x51100042185], [0, 1, 2, 2]⟩,
   ⟨8, 0o134134110123443310114434210341313130314344430344441130413334440, 0, 1, 2, 2,
    [0x190047526018, 0x1a1176420581, 0x1b1174510682, 0x1c1061450728, 0x1d1071503428,
    0x1e0053120478, 0x1f1005467128, 0x201156314780, 0x210375168402, 0x221513825407,
    0x231658243107, 0x241003745128, 0x251065402718, 0x261040256718, 0x270045670128,
    0x281061705428, 0x290130745182, 0x2a1120713584, 0x2b0016704528, 0x2c0567854102], [0, 1, 2, 3,
    0, 4, 1, 5, 6, 7, 2, 8, 3, 9, 10, 11, 0, 12, 13, 14, 15, 12, 16, 13, 17, 18, 14, 19, 15]⟩]

/-- The networks of the lemmas of part 2272 are well formed and occur in no representation. -/
theorem dead2272 : ∀ p ∈ lemmas2272.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunkW _
    (auts := auts)
    (prev :=
      [lemmas76.map (fun l => (l.n, l.code)),
       lemmas147.map (fun l => (l.n, l.code)),
       lemmas148.map (fun l => (l.n, l.code)),
       lemmas479.map (fun l => (l.n, l.code)),
       lemmas563.map (fun l => (l.n, l.code)),
       lemmas613.map (fun l => (l.n, l.code)),
       lemmas801.map (fun l => (l.n, l.code)),
       lemmas964.map (fun l => (l.n, l.code)),
       lemmas1110.map (fun l => (l.n, l.code)),
       lemmas1157.map (fun l => (l.n, l.code)),
       lemmas1285.map (fun l => (l.n, l.code)),
       lemmas1302.map (fun l => (l.n, l.code)),
       lemmas1310.map (fun l => (l.n, l.code)),
       lemmas1474.map (fun l => (l.n, l.code)),
       lemmas1481.map (fun l => (l.n, l.code)),
       lemmas1505.map (fun l => (l.n, l.code)),
       lemmas1588.map (fun l => (l.n, l.code)),
       lemmas1706.map (fun l => (l.n, l.code)),
       lemmas1714.map (fun l => (l.n, l.code)),
       lemmas1720.map (fun l => (l.n, l.code)),
       lemmas1722.map (fun l => (l.n, l.code)),
       lemmas1787.map (fun l => (l.n, l.code)),
       lemmas1841.map (fun l => (l.n, l.code)),
       lemmas1891.map (fun l => (l.n, l.code)),
       lemmas2011.map (fun l => (l.n, l.code)),
       lemmas2018.map (fun l => (l.n, l.code)),
       lemmas2055.map (fun l => (l.n, l.code)),
       lemmas2065.map (fun l => (l.n, l.code)),
       lemmas2175.map (fun l => (l.n, l.code)),
       lemmas2218.map (fun l => (l.n, l.code)),
       lemmas2231.map (fun l => (l.n, l.code)),
       lemmas2241.map (fun l => (l.n, l.code)),
       lemmas2246.map (fun l => (l.n, l.code)),
       lemmas2252.map (fun l => (l.n, l.code)),
       lemmas2257.map (fun l => (l.n, l.code)),
       lemmas2258.map (fun l => (l.n, l.code)),
       lemmas2259.map (fun l => (l.n, l.code)),
       lemmas2262.map (fun l => (l.n, l.code))])
    (refs :=
      [(15, 21), (32, 1), (33, 7), (22, 10), (18, 12), (23, 5), (17, 26), (0, 26), (28, 0),
       (21, 3), (14, 23), (12, 23), (30, 22), (5, 6), (20, 15), (13, 24), (35, 8), (8, 27),
       (9, 15), (25, 7), (36, 31), (3, 26), (4, 25), (19, 29), (37, 5), (24, 6), (11, 3), (1, 31),
       (7, 18), (29, 0), (31, 19), (7, 20), (7, 21), (34, 30), (6, 29), (7, 25), (7, 26), (24, 7),
       (10, 4), (2, 0), (1, 28), (26, 17), (27, 30), (1, 27), (16, 13)])
    (imports :=
      [(8, 0o434143340133214310331444330433413340143421310443143440134443410),
       (8, 0o114131310413343140443334140343313430144333410441433440133334410),
       (8, 0o144331310414343440133244110344334330134333410141424310433434440),
       (8, 0o434133340133414310341444330434413440333341330413144340234443120),
       (8, 0o241133220441334440334311430414311340114334110433334140324134330),
       (5, 0o114400010434000140430004340100044310),
       (8, 0o144434310313344430111344110242343120433331440444432340134433410),
       (8, 0o343414430414434440123323110334444230133143310434334340144243310),
       (6, 0o134430010413300340144004110340043430100334410),
       (8, 0o433443140443311340134113410334443330141434310343114430311141430),
       (8, 0o414313340413334140344134130334433430144134310133314410134344310),
       (7, 0o144133010134320410134404310443014340310334430103243110),
       (6, 0o414330040114400110334004130430034340100344310),
       (8, 0o144413310413344440314334130334443130134134310433434340134344310),
       (8, 0o344143330111344410341344130434311440313431330443434140134433410),
       (8, 0o431443340343134330413441440431343140313413330443341140134433410),
       (8, 0o431341340431343340143311310443231440344433430441433440133124410),
       (8, 0o341334430111434410344331130344431430143344410334334430144343310),
       (8, 0o434143340434133340133444310334414330134413310433344340133444310),
       (8, 0o441334440134433410434331340134134310114344310334334130243314320),
       (8, 0o431433340331344330132441310441341340334332430443441340134434410),
       (8, 0o433413440142433310134443410434442340431144340333344330143441310),
       (8, 0o443133440134333410134333310324414330344334230443334440143344410),
       (8, 0o143443310344433430413143440314144130344443130333314430233414320),
       (8, 0o333441430143314310434343440431143340113434310331131130444413340),
       (8, 0o414231140331142130413424340443121140341313430421443440212211220),
       (8, 0o134142310234123320341114330331414430423411340232211220233143320),
       (8, 0o343112430114223410341233130332414430423121340132222210143343310),
       (8, 0o321413230133342210143321310443243440132133410423433340122222210),
       (8, 0o341134130331142430411321340343211130442311440314433430112222110),
       (8, 0o144313110134312410341424330443134440312131430423143140112212210),
       (8, 0o444133240114331410231324120133214310342331330423333440121222210),
       (8, 0o113141410432124140141233310132312410324411330311222230244334120),
       (8, 0o341141330412134440421431140223412220221411220341343230434341440),
       (8, 0o124313310241431220114214410333431130144144310433323440131144310),
       (8, 0o131134410142223310344341430414312440131324110334234330143431310),
       (8, 0o314433230141142110343414430113441410332313130423443340122142210),
       (8, 0o124313110143432210433114440313233330442143140323313430212122220),
       (8, 0o431231140344132330334421430143224310132314410321343330212222220),
       (8, 0o124314210133442210134414310143233310442144440324443430222122220),
       (8, 0o314123230333142130143424310443213440132213410323443330222222220),
       (8, 0o413112340133424110434133340111413310424144140232211220234344320),
       (8, 0o344432330133424410314134330132143110124344310112212210234314120),
       (8, 0o444143240132142410143324310334212430142413310413434440222222120),
       (8, 0o121243410134413210222221320143424210134442410433123340443244340)])
    (CycleCode.dead_cons dead76 <|
      CycleCode.dead_cons dead147 <|
      CycleCode.dead_cons dead148 <|
      CycleCode.dead_cons dead479 <|
      CycleCode.dead_cons dead563 <|
      CycleCode.dead_cons dead613 <|
      CycleCode.dead_cons dead801 <|
      CycleCode.dead_cons dead964 <|
      CycleCode.dead_cons dead1110 <|
      CycleCode.dead_cons dead1157 <|
      CycleCode.dead_cons dead1285 <|
      CycleCode.dead_cons dead1302 <|
      CycleCode.dead_cons dead1310 <|
      CycleCode.dead_cons dead1474 <|
      CycleCode.dead_cons dead1481 <|
      CycleCode.dead_cons dead1505 <|
      CycleCode.dead_cons dead1588 <|
      CycleCode.dead_cons dead1706 <|
      CycleCode.dead_cons dead1714 <|
      CycleCode.dead_cons dead1720 <|
      CycleCode.dead_cons dead1722 <|
      CycleCode.dead_cons dead1787 <|
      CycleCode.dead_cons dead1841 <|
      CycleCode.dead_cons dead1891 <|
      CycleCode.dead_cons dead2011 <|
      CycleCode.dead_cons dead2018 <|
      CycleCode.dead_cons dead2055 <|
      CycleCode.dead_cons dead2065 <|
      CycleCode.dead_cons dead2175 <|
      CycleCode.dead_cons dead2218 <|
      CycleCode.dead_cons dead2231 <|
      CycleCode.dead_cons dead2241 <|
      CycleCode.dead_cons dead2246 <|
      CycleCode.dead_cons dead2252 <|
      CycleCode.dead_cons dead2257 <|
      CycleCode.dead_cons dead2258 <|
      CycleCode.dead_cons dead2259 <|
      CycleCode.dead_cons dead2262 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S4N0.RA1891
