/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S4N0.RA1891.Base
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part18
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part157
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part167
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part230
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part297
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part416
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part432
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part480
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part498
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part656
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part668
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part774
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1012
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1013
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1148
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1363
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1424
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1502
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1626
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1838
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1891
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1902
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1909
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1929
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2067
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2088
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2095
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2099
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2171
public import Solution.Theory.Chunks9

/-!
# The refutation of $1891_{3013}$, part 2172
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S4N0.RA1891

open Cslib.RelationAlgebra

/-- The lemmas of part 2172. -/
def lemmas2172 : List CycleCode.ChunkLemma :=
  [⟨8, 0o121223110343343230114341410341323130134234410313431330413434140, 0, 1, 1, 4,
    [0x00316048752, 0x10364018723, 0x21200032841, 0x30514820753, 0x41787641032, 0x50300148623,
    0x61648650123, 0x70150437281, 0x80781046523, 0x91401687423], [0, 1, 2, 3, 3, 0, 4, 5, 6, 5, 7,
    8, 9]⟩,
   ⟨8, 0o421342440134243210334441330134134310434424340132444310143414310, 0, 1, 3, 3,
    [0xa1043162058, 0xb1638516740, 0xc0334108765, 0xd1781534062, 0x21300068540, 0xe1223041865,
    0xf1351608437, 0x101103650487, 0x111668315204, 0x120101573486, 0x131512874053, 0x140320168573,
    0x150116432085, 0x160780154362, 0x171658314026], [0, 0, 1, 2, 3, 3, 4, 4, 5, 5, 6, 7, 8, 9, 4,
    4, 10, 11, 1, 2, 9, 12, 12, 13, 13, 4, 4, 14, 14]⟩,
   ⟨8, 0o414344340133123110144334310132433410134414310334232330133344310, 0, 1, 4, 4,
    [0x181648723510, 0x191343108275, 0x100207013856, 0x1a1316708543, 0x1b0573845210,
    0x1c0787653201, 0x1d1034015278, 0x1e1020354178, 0x1f1031204578, 0x201535867210,
    0x210467384510], [0, 1, 2, 3, 4, 4, 5, 6, 7, 8, 9, 10]⟩,
   ⟨8, 0o344114330344431430114244410313414130243144120424323440431443240, 0, 1, 3, 3,
    [0x220503867451, 0x230648730651], [0, 1]⟩,
   ⟨8, 0o113424310413224140431433140413443340131221110424243340434341240, 0, 1, 3, 3,
    [0x220507835461, 0x230648570361], [0, 1]⟩]

/-- The networks of the lemmas of part 2172 are well formed and occur in no representation. -/
theorem dead2172 : ∀ p ∈ lemmas2172.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunkW _
    (auts := auts)
    (prev :=
      [lemmas18.map (fun l => (l.n, l.code)),
       lemmas157.map (fun l => (l.n, l.code)),
       lemmas167.map (fun l => (l.n, l.code)),
       lemmas230.map (fun l => (l.n, l.code)),
       lemmas297.map (fun l => (l.n, l.code)),
       lemmas416.map (fun l => (l.n, l.code)),
       lemmas432.map (fun l => (l.n, l.code)),
       lemmas480.map (fun l => (l.n, l.code)),
       lemmas498.map (fun l => (l.n, l.code)),
       lemmas656.map (fun l => (l.n, l.code)),
       lemmas668.map (fun l => (l.n, l.code)),
       lemmas774.map (fun l => (l.n, l.code)),
       lemmas1012.map (fun l => (l.n, l.code)),
       lemmas1013.map (fun l => (l.n, l.code)),
       lemmas1148.map (fun l => (l.n, l.code)),
       lemmas1363.map (fun l => (l.n, l.code)),
       lemmas1424.map (fun l => (l.n, l.code)),
       lemmas1502.map (fun l => (l.n, l.code)),
       lemmas1626.map (fun l => (l.n, l.code)),
       lemmas1838.map (fun l => (l.n, l.code)),
       lemmas1891.map (fun l => (l.n, l.code)),
       lemmas1902.map (fun l => (l.n, l.code)),
       lemmas1909.map (fun l => (l.n, l.code)),
       lemmas1929.map (fun l => (l.n, l.code)),
       lemmas2067.map (fun l => (l.n, l.code)),
       lemmas2088.map (fun l => (l.n, l.code)),
       lemmas2095.map (fun l => (l.n, l.code)),
       lemmas2099.map (fun l => (l.n, l.code)),
       lemmas2171.map (fun l => (l.n, l.code))])
    (refs :=
      [(11, 3), (23, 22), (20, 5), (17, 3), (23, 23), (13, 16), (28, 1), (17, 4), (9, 26),
       (17, 5), (16, 29), (19, 16), (4, 25), (8, 20), (18, 23), (26, 11), (28, 3), (22, 6),
       (14, 12), (12, 26), (24, 10), (15, 25), (2, 28), (10, 19), (5, 27), (21, 23), (0, 12),
       (7, 1), (3, 5), (27, 29), (7, 4), (7, 5), (6, 18), (1, 11), (28, 4), (25, 11)])
    (imports :=
      [(8, 0o441433340341133430311411430111441110333311130223341320433143240),
       (8, 0o434213340311143330411144140433321140331111330223413320133431210),
       (5, 0o114400010434000140430004340100044310),
       (8, 0o143433310443113440313313430124143110144313210223134420133114210),
       (8, 0o421314440114122210334441130144334310344114430314244430142434110),
       (6, 0o144330010444300440133004410330034330100333310),
       (8, 0o331413430211344320443441140343141430313133430443443140144413410),
       (8, 0o411243340341114130314411430213321120233414120333143330434133340),
       (8, 0o413114440414333140334143130414314340333134130414314340143433110),
       (8, 0o341141330334144430413441340343314130122413410341443230134432410),
       (8, 0o134414410433341340311344330241343120431131440344431330141431410),
       (8, 0o144341310341144430312434430323131130344412230131443410134314310),
       (8, 0o134134310413133340132444110343413330144312410424343440133444210),
       (8, 0o411343140343131130443131440133333410144413310443313440211334420),
       (8, 0o344112330314134430114434110334414130433114340342344330134343410),
       (8, 0o313344230314342130414333140413334140311434130114433110422331140),
       (7, 0o343114030144330410343203430143014410310133430104323110),
       (8, 0o133124410344141330443313440311314430334213130444431340141134410),
       (8, 0o144413310423434440233414220311443330144143110333341430134144310),
       (8, 0o142313410134433410134332310132434310141144310333332430443341340),
       (8, 0o312244430133444110434232340414423340111444110234424120344341330),
       (8, 0o443113440342341430131333410441312340344131430343431430141334410),
       (8, 0o331414430141433310443411440331441430133143310444341340243143420),
       (8, 0o443433140143433410413333440311343130144343110443331440213334420),
       (8, 0o134112310114433310341344130134414410343141330442334440133443410),
       (8, 0o123143110434143240134343310344414330113414410333434130113443310),
       (8, 0o231342420341144330411341440343331130321411430132433210144431310),
       (8, 0o314144330314134130133444110132414310433413340334342330134443310),
       (8, 0o114334410413434140131324110443333340143341410334333430144233310),
       (8, 0o134314410321431330144434210443331440313144430344343130141333410),
       (8, 0o413443440343143130314443430141443110232414420333441330143442310),
       (8, 0o413134440412433140443343140344312430132343410134334310143432310),
       (8, 0o344414330411344440113334110312441130334133130444432340134344410),
       (8, 0o434312340314143330314344130134434110124114310332434230133444310),
       (8, 0o331344430141314310141331410343331430444431440134133410244334320),
       (8, 0o143441310413433440133443110341443330144443410331341430233444320)])
    (CycleCode.dead_cons dead18 <|
      CycleCode.dead_cons dead157 <|
      CycleCode.dead_cons dead167 <|
      CycleCode.dead_cons dead230 <|
      CycleCode.dead_cons dead297 <|
      CycleCode.dead_cons dead416 <|
      CycleCode.dead_cons dead432 <|
      CycleCode.dead_cons dead480 <|
      CycleCode.dead_cons dead498 <|
      CycleCode.dead_cons dead656 <|
      CycleCode.dead_cons dead668 <|
      CycleCode.dead_cons dead774 <|
      CycleCode.dead_cons dead1012 <|
      CycleCode.dead_cons dead1013 <|
      CycleCode.dead_cons dead1148 <|
      CycleCode.dead_cons dead1363 <|
      CycleCode.dead_cons dead1424 <|
      CycleCode.dead_cons dead1502 <|
      CycleCode.dead_cons dead1626 <|
      CycleCode.dead_cons dead1838 <|
      CycleCode.dead_cons dead1891 <|
      CycleCode.dead_cons dead1902 <|
      CycleCode.dead_cons dead1909 <|
      CycleCode.dead_cons dead1929 <|
      CycleCode.dead_cons dead2067 <|
      CycleCode.dead_cons dead2088 <|
      CycleCode.dead_cons dead2095 <|
      CycleCode.dead_cons dead2099 <|
      CycleCode.dead_cons dead2171 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S4N0.RA1891
