/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S4N0.RA1891.Base
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part490
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part781
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part801
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part972
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part996
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1013
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1249
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1256
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1302
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1515
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1712
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1725
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1738
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1742
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1853
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1891
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1946
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2028
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2060
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2061
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2074
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2185
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2190
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2193
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2222
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2226
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2240
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2247
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2255
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2258
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2268
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2271
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2413
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2420
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2421
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2426
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2428
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2441
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2451
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2491
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2498
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2499
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2502
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2503
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2505
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2506
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2517
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2518
public import Solution.Theory.Chunks9

/-!
# The refutation of $1891_{3013}$, part 2520
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S4N0.RA1891

open Cslib.RelationAlgebra

/-- The lemmas of part 2520. -/
def lemmas2520 : List CycleCode.ChunkLemma :=
  [⟨8, 0o141333310143143410443331440333333430141313310223433420433331240, 0, 1, 4, 3,
    [0x01781576430, 0x10514825603, 0x21554862130, 0x31445681230, 0x41000307458], [0, 1, 2, 3, 4]⟩,
   ⟨8, 0o441333340343433430313141430113433110422343140143313210433442440, 0, 1, 3, 4,
    [0x10506837415, 0x31467480351, 0x50364018375, 0x60014730568, 0x21576843051, 0x70648760315,
    0x80113540786, 0x91783014765, 0xa1040635178, 0xb1123157480, 0xc0100024186, 0xd1025743108], [0,
    1, 2, 3, 4, 5, 6, 7, 8, 9, 0, 1, 4, 10, 2, 3, 4, 10, 10, 7, 8, 11]⟩,
   ⟨8, 0o444133440231142420333434330114211310434313140413444340442324140, 0, 1, 3, 3,
    [0xe0454187320, 0xf0785743102, 0x30417385620, 0x100781753620, 0x110413687502], [0, 1, 0, 1, 2,
    3, 4, 2]⟩,
   ⟨8, 0o113343410231142120134133310414331340314414130433414140442334340, 0, 1, 3, 3,
    [0x121402784531, 0x131780427531, 0x140474285031, 0x150204627831, 0x160576824031,
    0x171783542160, 0xc0400087342, 0x180235142806, 0x190787425031], [0, 1, 2, 3, 4, 3, 5, 6, 7,
    8]⟩,
   ⟨8, 0o214214320212413120344134130443422440143144410334113430433343340, 0, 1, 4, 1,
    [0x1a1608261534, 0x1b1416384205, 0x1c1063102548, 0x1d0100072584, 0x1e1150423681,
    0x1f0404781523, 0x201014362508, 0x210246150823, 0x220608173204, 0x231265140823,
    0x220608137204, 0x241030157248], [0, 1, 1, 2, 3, 4, 4, 5, 6, 7, 8, 9, 10, 11]⟩,
   ⟨8, 0o131134210343433330344421430413313440311344130314343130423231140, 0, 1, 4, 3,
    [0x251375168324, 0x261628746531, 0x271245726813, 0x281785426731, 0x290116274385,
    0x2a0132514786, 0x2b1505813624, 0x1d0400085342, 0x2c0367428513, 0x40300248631,
    0x1d0100031785], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]⟩,
   ⟨8, 0o423112340143343210211423420132413110444131340312442430133244110, 0, 1, 4, 3,
    [0x2d0336748120, 0x2e0107612384, 0x2f1401086573, 0x300237645802], [0, 1, 2, 0, 3]⟩,
   ⟨8, 0o343142330344121430341243430142414410123411410132222210231443320, 0, 1, 4, 4,
    [0x310557834106, 0x320371508643, 0x331156170483, 0x341556842037, 0x351547815360,
    0x360046507138, 0x370546801357, 0x381658160743, 0x390245036817, 0x3a1373648051], [0, 1, 2, 3,
    4, 5, 6, 0, 2, 4, 5, 0, 7, 8, 9, 1]⟩]

/-- The networks of the lemmas of part 2520 are well formed and occur in no representation. -/
theorem dead2520 : ∀ p ∈ lemmas2520.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunkW _
    (auts := auts)
    (prev :=
      [lemmas490.map (fun l => (l.n, l.code)),
       lemmas781.map (fun l => (l.n, l.code)),
       lemmas801.map (fun l => (l.n, l.code)),
       lemmas972.map (fun l => (l.n, l.code)),
       lemmas996.map (fun l => (l.n, l.code)),
       lemmas1013.map (fun l => (l.n, l.code)),
       lemmas1249.map (fun l => (l.n, l.code)),
       lemmas1256.map (fun l => (l.n, l.code)),
       lemmas1302.map (fun l => (l.n, l.code)),
       lemmas1515.map (fun l => (l.n, l.code)),
       lemmas1712.map (fun l => (l.n, l.code)),
       lemmas1725.map (fun l => (l.n, l.code)),
       lemmas1738.map (fun l => (l.n, l.code)),
       lemmas1742.map (fun l => (l.n, l.code)),
       lemmas1853.map (fun l => (l.n, l.code)),
       lemmas1891.map (fun l => (l.n, l.code)),
       lemmas1946.map (fun l => (l.n, l.code)),
       lemmas2028.map (fun l => (l.n, l.code)),
       lemmas2060.map (fun l => (l.n, l.code)),
       lemmas2061.map (fun l => (l.n, l.code)),
       lemmas2074.map (fun l => (l.n, l.code)),
       lemmas2185.map (fun l => (l.n, l.code)),
       lemmas2190.map (fun l => (l.n, l.code)),
       lemmas2193.map (fun l => (l.n, l.code)),
       lemmas2222.map (fun l => (l.n, l.code)),
       lemmas2226.map (fun l => (l.n, l.code)),
       lemmas2240.map (fun l => (l.n, l.code)),
       lemmas2247.map (fun l => (l.n, l.code)),
       lemmas2255.map (fun l => (l.n, l.code)),
       lemmas2258.map (fun l => (l.n, l.code)),
       lemmas2268.map (fun l => (l.n, l.code)),
       lemmas2271.map (fun l => (l.n, l.code)),
       lemmas2413.map (fun l => (l.n, l.code)),
       lemmas2420.map (fun l => (l.n, l.code)),
       lemmas2421.map (fun l => (l.n, l.code)),
       lemmas2426.map (fun l => (l.n, l.code)),
       lemmas2428.map (fun l => (l.n, l.code)),
       lemmas2441.map (fun l => (l.n, l.code)),
       lemmas2451.map (fun l => (l.n, l.code)),
       lemmas2491.map (fun l => (l.n, l.code)),
       lemmas2498.map (fun l => (l.n, l.code)),
       lemmas2499.map (fun l => (l.n, l.code)),
       lemmas2502.map (fun l => (l.n, l.code)),
       lemmas2503.map (fun l => (l.n, l.code)),
       lemmas2505.map (fun l => (l.n, l.code)),
       lemmas2506.map (fun l => (l.n, l.code)),
       lemmas2517.map (fun l => (l.n, l.code)),
       lemmas2518.map (fun l => (l.n, l.code))])
    (refs :=
      [(13, 2), (14, 15), (46, 28), (23, 3), (5, 16), (32, 17), (31, 17), (17, 20), (12, 0),
       (25, 2), (20, 10), (4, 5), (40, 0), (4, 6), (18, 13), (31, 15), (46, 29), (30, 10),
       (33, 18), (41, 15), (33, 19), (23, 15), (47, 2), (0, 24), (3, 1), (29, 19), (24, 10),
       (1, 13), (34, 20), (15, 5), (38, 10), (46, 2), (11, 5), (36, 1), (44, 3), (36, 2),
       (27, 24), (45, 22), (22, 22), (21, 30), (47, 17), (8, 1), (19, 7), (28, 19), (16, 11),
       (43, 14), (39, 30), (10, 27), (47, 7), (2, 10), (26, 14), (35, 7), (42, 14), (2, 9),
       (37, 20), (46, 7), (7, 24), (9, 11), (6, 2)])
    (imports :=
      [(8, 0o413314340443433140313343430114433110344143130444334440133444410),
       (8, 0o332344430134433310113442310312134130134443110334342330143414310),
       (8, 0o311443430134444110314331330134444110212444320333434130144342310),
       (8, 0o333444430114434310431443140413344340233441120124343310144433210),
       (6, 0o144330010444300440133004410330034330100333310),
       (8, 0o433134340434113340432343340423114340113312210314133130433413140),
       (8, 0o332413430114344310334442130213144320433134140333443330144413310),
       (8, 0o314413330113241110433344140333343330244123320213433420131434110),
       (8, 0o213434320112323110344433130413442440333334130144243310133343410),
       (8, 0o243311120221441420334433230444131340134144410331444330411314340),
       (8, 0o331441330423344340444311240124243410134434210431434340134124310),
       (8, 0o314411330214122120144334110343344430114114410331233130432334340),
       (5, 0o114400010334000130430004340100044310),
       (8, 0o441313340341133430144411410143331410222114420333343230433132340),
       (8, 0o341433330414112440333441130143344310134313410443143340132434410),
       (8, 0o141433310433433440413431340142143110344343430443342440133314410),
       (8, 0o311413330343444130414341440323343130144144210123433410134434210),
       (8, 0o343344430141344410142213410413331440443432140334423430144133310),
       (8, 0o434443340311343330341444130311441430133431110413441340133443110),
       (8, 0o431121440443433340141331410334313430144241310411334440143334110),
       (8, 0o344143330141344410143344410231311420331433330443431340134431410),
       (8, 0o323434430313444230113143110413443140433343140334413330144443310),
       (8, 0o114343310313214130143334110133433410344423330443133440134344410),
       (8, 0o121344410434113240131241310134434310314411330334124130243444320),
       (8, 0o314334130114232110443444140113334410431323140334343330212431320),
       (8, 0o144233310341433430113444410433421140331343330443343340133441410),
       (8, 0o344344330141441410343134430122131410134443210344412330331314430),
       (8, 0o131443110241342320131431410143441310334431430433443340412344340),
       (8, 0o214321320341331130341414430443331440334231430431343340131134310),
       (5, 0o114400010434000140430004340100044310),
       (8, 0o443323140344433430331443430134434310213241320313344130113443110),
       (8, 0o434433340413344340141124110133343410134331310443413340134234410),
       (8, 0o431413140313431330213441120324443130344143230443344440311444430),
       (8, 0o133414410123342310141343210334443430433131340414434340142443110),
       (7, 0o131441010443430340213401420134043110340443330401344440),
       (8, 0o211443220144433110431431440323344330344441230313343430123334110),
       (8, 0o433213440344433330134413410134424310134144310333344330143144310),
       (8, 0o431314140341334330441441440143331410113131410434343140114433310),
       (8, 0o141334410331314430114131310343431130444334440334113430144344310),
       (8, 0o411334340434133140413311340314434130144313110424334440133144210),
       (8, 0o331132430434433340131341310344414330144341410132334410143444310),
       (8, 0o334313430414313340313144130114334110443133140343114430143433410),
       (8, 0o341413330431314440433431340343341330144133410413143440134334110),
       (8, 0o233141420133434310411313340144413110443441440331334430144143310),
       (8, 0o144133310134341410113344310443314140133333410443433340131433410),
       (8, 0o311344430444433140312131430123434110344442230314313430143344110),
       (8, 0o331144430421133340433441240343211330443413440314343430143423110),
       (7, 0o143323010342430430131403410134032310210241320103344110),
       (8, 0o131134410432131340414331340234312120121314310444334240141331410),
       (8, 0o424324340113233210414424140123433110244224220224343420133244210),
       (8, 0o243133120224222420423343240414314240224323120443234240112434410),
       (8, 0o423341340241313220222323420441131240334432430111131310333214130),
       (8, 0o414133340131134110143334310331411430413313340443331140134343410),
       (8, 0o412413340123144110313232230222243120343113230343422430134323410),
       (8, 0o434321140313241330442424140323433430211222220241443120411241440),
       (8, 0o414213340112433110444244140234322420222144320413324240433432140),
       (8, 0o124334310313123230222224120143333210434312440414223340133234110),
       (8, 0o341422330443124440314231430442143140223214420412222240234313120),
       (8, 0o144143210313432430311424130234213120323441330323344230222223220)])
    (CycleCode.dead_cons dead490 <|
      CycleCode.dead_cons dead781 <|
      CycleCode.dead_cons dead801 <|
      CycleCode.dead_cons dead972 <|
      CycleCode.dead_cons dead996 <|
      CycleCode.dead_cons dead1013 <|
      CycleCode.dead_cons dead1249 <|
      CycleCode.dead_cons dead1256 <|
      CycleCode.dead_cons dead1302 <|
      CycleCode.dead_cons dead1515 <|
      CycleCode.dead_cons dead1712 <|
      CycleCode.dead_cons dead1725 <|
      CycleCode.dead_cons dead1738 <|
      CycleCode.dead_cons dead1742 <|
      CycleCode.dead_cons dead1853 <|
      CycleCode.dead_cons dead1891 <|
      CycleCode.dead_cons dead1946 <|
      CycleCode.dead_cons dead2028 <|
      CycleCode.dead_cons dead2060 <|
      CycleCode.dead_cons dead2061 <|
      CycleCode.dead_cons dead2074 <|
      CycleCode.dead_cons dead2185 <|
      CycleCode.dead_cons dead2190 <|
      CycleCode.dead_cons dead2193 <|
      CycleCode.dead_cons dead2222 <|
      CycleCode.dead_cons dead2226 <|
      CycleCode.dead_cons dead2240 <|
      CycleCode.dead_cons dead2247 <|
      CycleCode.dead_cons dead2255 <|
      CycleCode.dead_cons dead2258 <|
      CycleCode.dead_cons dead2268 <|
      CycleCode.dead_cons dead2271 <|
      CycleCode.dead_cons dead2413 <|
      CycleCode.dead_cons dead2420 <|
      CycleCode.dead_cons dead2421 <|
      CycleCode.dead_cons dead2426 <|
      CycleCode.dead_cons dead2428 <|
      CycleCode.dead_cons dead2441 <|
      CycleCode.dead_cons dead2451 <|
      CycleCode.dead_cons dead2491 <|
      CycleCode.dead_cons dead2498 <|
      CycleCode.dead_cons dead2499 <|
      CycleCode.dead_cons dead2502 <|
      CycleCode.dead_cons dead2503 <|
      CycleCode.dead_cons dead2505 <|
      CycleCode.dead_cons dead2506 <|
      CycleCode.dead_cons dead2517 <|
      CycleCode.dead_cons dead2518 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S4N0.RA1891
