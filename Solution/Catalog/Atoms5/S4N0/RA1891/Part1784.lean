/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S4N0.RA1891.Base
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part23
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part150
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part204
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part253
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part258
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part259
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part456
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part573
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part574
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part807
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1052
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1078
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1081
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1176
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1303
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1310
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1331
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1536
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1551
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1560
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1595
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1614
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1734
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1739
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1754
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1767
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1775
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1777
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1779
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1780
public import Solution.Theory.Chunks9

/-!
# The refutation of $1891_{3013}$, part 1784
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S4N0.RA1891

open Cslib.RelationAlgebra

/-- The lemmas of part 1784. -/
def lemmas1784 : List CycleCode.ChunkLemma :=
  [⟨8, 0o114314410314441130134344110132234310114144310324432130341424230, 0, 1, 3, 4,
    [0x00103145786, 0x11407385612, 0x20536872150, 0x30021573608, 0x41648065713, 0x50510846357,
    0x60375608413], [0, 1, 2, 3, 3, 4, 5, 6]⟩,
   ⟨8, 0o441314340134231410434331340334434330444124340134334410131344310, 0, 1, 2, 3,
    [0x70505847610, 0x11668713542], [0, 1, 0]⟩,
   ⟨8, 0o434134340131313310321424330343111230143331410344143430433213440, 0, 1, 3, 3,
    [0x10608627415], [0]⟩,
   ⟨8, 0o433141340431341340434313340413411340342434130331433430131142310, 0, 1, 4, 4,
    [0x80424685017, 0x90112475086, 0xa0648250317, 0xb1002415768, 0xc0105742186, 0xd1127154086,
    0xe1305478123, 0xf1571805432, 0x100475081423, 0x110305718423, 0x120304518723, 0x130678351024],
    [0, 1, 2, 3, 4, 5, 6, 7, 8, 6, 8, 9, 10, 11]⟩,
   ⟨8, 0o343441330414331440321333130142444210331431430431332340131341310, 0, 1, 4, 4,
    [0xe1317268054, 0x110317608254, 0xf1560817245, 0x100467180254, 0x120312708654, 0x141668427051,
    0x150276425810, 0xa0628571406, 0x161372418506, 0x171205264817, 0x130668470152], [0, 1, 2, 3,
    4, 5, 6, 7, 8, 9, 0, 1, 2, 3, 4, 10]⟩,
   ⟨8, 0o414432340311324130341344130344141430143331410342234430134413410, 0, 1, 3, 3,
    [0x180423086475, 0x191071205438], [0, 1]⟩,
   ⟨8, 0o311444430113344110431231140411343340231431120334421330144331310, 0, 1, 2, 4,
    [0x1a1254736801, 0x1b1101456783, 0x1c0264057832, 0x1d0074560138, 0x1e0107425683], [0, 1, 2, 3,
    0, 4]⟩,
   ⟨8, 0o411133440323411130341341230314113430133341110133134310441413340, 0, 1, 2, 4,
    [0x1f0406583712, 0x201172351680, 0x211121356780, 0x220051726308, 0x231131725680,
    0x240153612780], [0, 1, 2, 3, 0, 1, 0, 1, 2, 3, 4, 5, 4]⟩,
   ⟨8, 0o132212210411343340334112130413321340143134110312413430423133140, 0, 1, 4, 2,
    [0x250400380427, 0x260340378165, 0x1f0415384602, 0x201162430581, 0x231140623581,
    0x211120435681, 0x220030625418, 0x240134502681], [0, 0, 1, 2, 2, 2, 3, 3, 3, 4, 4, 5, 5, 5, 6,
    6, 6, 1, 7, 7]⟩,
   ⟨8, 0o111344310222141120341431230414432440311411130144444110331341430, 0, 1, 2, 3,
    [0x1f1403584712, 0x210121453780, 0x230141725380, 0x241154312780, 0x200172451380,
    0x221051723408], [0, 0, 0, 1, 1, 2, 2, 3, 4, 4, 5]⟩,
   ⟨8, 0o143144110414134440331133130144414310132411410334314330114342310, 0, 1, 4, 2,
    [0x270363758412, 0x280116547083], [0, 1]⟩]

/-- The networks of the lemmas of part 1784 are well formed and occur in no representation. -/
theorem dead1784 : ∀ p ∈ lemmas1784.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunkW _
    (auts := auts)
    (prev :=
      [lemmas23.map (fun l => (l.n, l.code)),
       lemmas150.map (fun l => (l.n, l.code)),
       lemmas204.map (fun l => (l.n, l.code)),
       lemmas253.map (fun l => (l.n, l.code)),
       lemmas258.map (fun l => (l.n, l.code)),
       lemmas259.map (fun l => (l.n, l.code)),
       lemmas456.map (fun l => (l.n, l.code)),
       lemmas573.map (fun l => (l.n, l.code)),
       lemmas574.map (fun l => (l.n, l.code)),
       lemmas807.map (fun l => (l.n, l.code)),
       lemmas1052.map (fun l => (l.n, l.code)),
       lemmas1078.map (fun l => (l.n, l.code)),
       lemmas1081.map (fun l => (l.n, l.code)),
       lemmas1176.map (fun l => (l.n, l.code)),
       lemmas1303.map (fun l => (l.n, l.code)),
       lemmas1310.map (fun l => (l.n, l.code)),
       lemmas1331.map (fun l => (l.n, l.code)),
       lemmas1536.map (fun l => (l.n, l.code)),
       lemmas1551.map (fun l => (l.n, l.code)),
       lemmas1560.map (fun l => (l.n, l.code)),
       lemmas1595.map (fun l => (l.n, l.code)),
       lemmas1614.map (fun l => (l.n, l.code)),
       lemmas1734.map (fun l => (l.n, l.code)),
       lemmas1739.map (fun l => (l.n, l.code)),
       lemmas1754.map (fun l => (l.n, l.code)),
       lemmas1767.map (fun l => (l.n, l.code)),
       lemmas1775.map (fun l => (l.n, l.code)),
       lemmas1777.map (fun l => (l.n, l.code)),
       lemmas1779.map (fun l => (l.n, l.code)),
       lemmas1780.map (fun l => (l.n, l.code))])
    (refs :=
      [(25, 5), (29, 4), (26, 8), (28, 23), (22, 22), (23, 21), (10, 30), (15, 23), (11, 9),
       (11, 10), (12, 3), (11, 2), (5, 0), (4, 28), (0, 17), (1, 22), (2, 22), (18, 26), (19, 8),
       (28, 12), (16, 29), (21, 29), (19, 7), (17, 10), (29, 5), (20, 22), (8, 0), (7, 23),
       (29, 12), (7, 31), (3, 30), (24, 14), (29, 15), (6, 7), (6, 8), (6, 9), (6, 10), (14, 15),
       (9, 6), (13, 1), (27, 8)])
    (imports :=
      [(8, 0o432443140113344310234442120141143310133434410313441330214413120),
       (8, 0o334314230441131340343114430343131430443113440334313430421113340),
       (8, 0o413113440314431130134433110141414310342144430333341430441342340),
       (8, 0o341142330341434430133441410314111330443443140132344410334413330),
       (8, 0o121132110443133240133431410413313340144313110342343430113334410),
       (8, 0o342413430321444430134432210111441310431144140333441330144341310),
       (8, 0o114144310344133130131444410323414330244411220214343420133444110),
       (7, 0o144133010134320410134404310443014340310334430103243110),
       (8, 0o131433410334433330241441320144444410133341410133344310143443310),
       (8, 0o331314430144313310344331430334434430144134310414134440243344120),
       (8, 0o114443310314144130433344140133344310213413320413433140134433110),
       (8, 0o431141340143344310434411440413313340433434140331443330234133320),
       (8, 0o134314110344314330341444430133334410333131330444143340214433420),
       (8, 0o343144430144433410441333440313314430344441130314333430243334120),
       (8, 0o134314210341434330414134440113131110342144130434313440424312340),
       (8, 0o144441310314434430311244130132444110343441330311322430434443140),
       (8, 0o334134130113443310414324140413213140334344130144433310313224430),
       (8, 0o131443210333443330113411310433443140132443310143443310323142430),
       (8, 0o411433240431314140333431330413441340432333140413143340324342130),
       (8, 0o313134330114441110342343130314414430133342110344434330131443410),
       (8, 0o414413440111343110343424130341341430431133440413441340443231140),
       (8, 0o334441330134331310431244340114344310333431130441324340131433410),
       (8, 0o341434430331144430214311320341441130433314440434431340144143310),
       (8, 0o441331440134443410431331340134434310124341310331434230143344310),
       (8, 0o144343110311344430341344130311431430143431110433431440114443310),
       (8, 0o244133120414334440313134130314414130433333140443314340114343410),
       (8, 0o314124230131241110341334330411411440133221110234431320121343310),
       (8, 0o144332110123334410311234230112433110414331140232322120114344310),
       (8, 0o141323310341241430342131430123131410144222210113413410231314120),
       (8, 0o113444210413142140132323110443243340112412410344433130122222410),
       (8, 0o433342140141314310141243410133231410123431310232123220114423310),
       (8, 0o142344310313414430141312110144333410131441410334134330134131310),
       (8, 0o411433340111344110344141130441341440133334410413411340234433120),
       (8, 0o111344410441433140341141430413331440311441130334313130243431320),
       (8, 0o311344430311344130341441130413331440313431130314443130244433120),
       (8, 0o411344440414133140413331140134434110413413340114334110243343120),
       (8, 0o433114440331133330144113310134411410333114330444314340243143420),
       (6, 0o434120040431200340312004330120011110100222210),
       (8, 0o342331330324431430244132220221334420211344220411311140431331140),
       (8, 0o414213140132131110413444340131122110123113310443341240311413430),
       (8, 0o314412330411424140343134130341141430141143410422211440234311220)])
    (CycleCode.dead_cons dead23 <|
      CycleCode.dead_cons dead150 <|
      CycleCode.dead_cons dead204 <|
      CycleCode.dead_cons dead253 <|
      CycleCode.dead_cons dead258 <|
      CycleCode.dead_cons dead259 <|
      CycleCode.dead_cons dead456 <|
      CycleCode.dead_cons dead573 <|
      CycleCode.dead_cons dead574 <|
      CycleCode.dead_cons dead807 <|
      CycleCode.dead_cons dead1052 <|
      CycleCode.dead_cons dead1078 <|
      CycleCode.dead_cons dead1081 <|
      CycleCode.dead_cons dead1176 <|
      CycleCode.dead_cons dead1303 <|
      CycleCode.dead_cons dead1310 <|
      CycleCode.dead_cons dead1331 <|
      CycleCode.dead_cons dead1536 <|
      CycleCode.dead_cons dead1551 <|
      CycleCode.dead_cons dead1560 <|
      CycleCode.dead_cons dead1595 <|
      CycleCode.dead_cons dead1614 <|
      CycleCode.dead_cons dead1734 <|
      CycleCode.dead_cons dead1739 <|
      CycleCode.dead_cons dead1754 <|
      CycleCode.dead_cons dead1767 <|
      CycleCode.dead_cons dead1775 <|
      CycleCode.dead_cons dead1777 <|
      CycleCode.dead_cons dead1779 <|
      CycleCode.dead_cons dead1780 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S4N0.RA1891
