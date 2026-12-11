/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S4N0.RA1891.Base
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part104
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part109
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part324
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part335
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part354
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part389
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part458
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part605
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part719
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part739
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part867
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part885
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part911
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1019
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1187
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1384
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1426
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1510
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1546
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1611
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1634
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1692
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1742
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1891
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1927
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2073
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2088
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2109
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2131
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2136
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2147
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2175
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2194
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2213
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2273
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2294
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2295
public import Solution.Theory.Chunks9

/-!
# The refutation of $1891_{3013}$, part 2296
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S4N0.RA1891

open Cslib.RelationAlgebra

/-- The lemmas of part 2296. -/
def lemmas2296 : List CycleCode.ChunkLemma :=
  [⟨6, 0o344130030344100430314004430130014110400314340, 0, 1, 2, 1, [0x00103502461,
    0x11000453216, 0x20200325641, 0x31302056341], [0, 1, 2, 3]⟩,
   ⟨8, 0o423134140211433220311233130443411140342341430334323430113342310, 0, 1, 4, 4,
    [0x41350218364, 0x51780617543, 0x61658201647, 0x70472584610, 0x80310758643, 0x90628103546,
    0xa1787045612, 0xb0608521364, 0xc1016045278, 0xd1658462710], [0, 1, 2, 3, 4, 5, 6, 7, 7, 8,
    9]⟩,
   ⟨8, 0o414313140431344140343334330111431410344133130443431440214344420, 0, 1, 4, 2,
    [0xe1273541806, 0xf1454683107, 0x100151624387, 0x111254721863, 0x120436584170, 0x131362518374,
    0x141313468507, 0x151114723680, 0x160783561427], [0, 1, 2, 3, 0, 4, 5, 6, 1, 7, 8]⟩,
   ⟨8, 0o413114340331433130224413320344411230441144440334344430133141310, 0, 1, 4, 3,
    [0x171200027810, 0x180200724810, 0x170100001384, 0x190264752810, 0x1a0245726801,
    0x1b0668501427, 0x1c0668172054, 0x171100050786, 0x1d1042710568], [0, 0, 0, 0, 1, 0, 0, 1, 0,
    2, 2, 2, 2, 2, 2, 3, 4, 5, 6, 7, 8]⟩,
   ⟨8, 0o414131440424123140134434210443314340344314430331243430143334310, 0, 1, 4, 3,
    [0x171200045810, 0x180200543810, 0x1e0638562410], [0, 1, 2, 2, 0, 0]⟩,
   ⟨8, 0o214433320414323140431434140343344330144331410143243410133334410, 0, 1, 4, 3,
    [0x1e0638564710, 0x171200075810, 0x180200573810], [0, 1, 2, 1, 1, 0, 1]⟩,
   ⟨8, 0o214413320441423140343434430314441430133143110413244340133343110, 0, 1, 4, 3,
    [0x180200574810, 0x1e0648563710, 0x171200075810], [0, 1, 2, 0, 1, 2, 2]⟩,
   ⟨8, 0o134231310433441340432114340413423340131342110341413330431141440, 0, 1, 3, 3,
    [0x1f1417580624, 0x201205617842, 0x211261507842, 0x220376108542, 0x231263105842,
    0x241110645287, 0x250787501642, 0x261246203817, 0x270510854267, 0x280304128576,
    0x290215204876, 0x2a1065710248, 0x2b1780671524, 0x2c1352048176, 0x2d1217406825], [0, 1, 2, 3,
    4, 5, 6, 7, 8, 9, 7, 10, 11, 12, 13, 8, 9, 12, 13, 8, 9, 14, 10, 11]⟩]

/-- The networks of the lemmas of part 2296 are well formed and occur in no representation. -/
theorem dead2296 : ∀ p ∈ lemmas2296.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunkW _
    (auts := auts)
    (prev :=
      [lemmas104.map (fun l => (l.n, l.code)),
       lemmas109.map (fun l => (l.n, l.code)),
       lemmas324.map (fun l => (l.n, l.code)),
       lemmas335.map (fun l => (l.n, l.code)),
       lemmas354.map (fun l => (l.n, l.code)),
       lemmas389.map (fun l => (l.n, l.code)),
       lemmas458.map (fun l => (l.n, l.code)),
       lemmas605.map (fun l => (l.n, l.code)),
       lemmas719.map (fun l => (l.n, l.code)),
       lemmas739.map (fun l => (l.n, l.code)),
       lemmas867.map (fun l => (l.n, l.code)),
       lemmas885.map (fun l => (l.n, l.code)),
       lemmas911.map (fun l => (l.n, l.code)),
       lemmas1019.map (fun l => (l.n, l.code)),
       lemmas1187.map (fun l => (l.n, l.code)),
       lemmas1384.map (fun l => (l.n, l.code)),
       lemmas1426.map (fun l => (l.n, l.code)),
       lemmas1510.map (fun l => (l.n, l.code)),
       lemmas1546.map (fun l => (l.n, l.code)),
       lemmas1611.map (fun l => (l.n, l.code)),
       lemmas1634.map (fun l => (l.n, l.code)),
       lemmas1692.map (fun l => (l.n, l.code)),
       lemmas1742.map (fun l => (l.n, l.code)),
       lemmas1891.map (fun l => (l.n, l.code)),
       lemmas1927.map (fun l => (l.n, l.code)),
       lemmas2073.map (fun l => (l.n, l.code)),
       lemmas2088.map (fun l => (l.n, l.code)),
       lemmas2109.map (fun l => (l.n, l.code)),
       lemmas2131.map (fun l => (l.n, l.code)),
       lemmas2136.map (fun l => (l.n, l.code)),
       lemmas2147.map (fun l => (l.n, l.code)),
       lemmas2175.map (fun l => (l.n, l.code)),
       lemmas2194.map (fun l => (l.n, l.code)),
       lemmas2213.map (fun l => (l.n, l.code)),
       lemmas2273.map (fun l => (l.n, l.code)),
       lemmas2294.map (fun l => (l.n, l.code)),
       lemmas2295.map (fun l => (l.n, l.code))])
    (refs :=
      [(18, 13), (19, 12), (34, 1), (36, 0), (0, 13), (2, 2), (22, 3), (32, 4), (1, 2), (33, 20),
       (14, 20), (13, 20), (15, 22), (36, 2), (30, 5), (20, 17), (36, 4), (26, 16), (24, 0),
       (8, 18), (24, 1), (11, 2), (35, 3), (23, 5), (31, 0), (36, 8), (21, 23), (16, 12),
       (25, 27), (9, 4), (36, 9), (4, 13), (10, 19), (6, 10), (7, 29), (3, 15), (36, 14), (27, 8),
       (17, 21), (28, 13), (10, 21), (29, 28), (12, 10), (5, 16), (35, 12), (10, 22)])
    (imports :=
      [(7, 0o443321040343210430312403430421033140140222210101141410),
       (7, 0o143432010443320440331203430412043340120331110102222210),
       (7, 0o433214040344310330434103440331024330110134310404111140),
       (7, 0o434431040423130340434104240331043330410314340301311130),
       (8, 0o412312440413243140414332140334433130131124310132434310143341310),
       (8, 0o333234130411432340432113140324321330241342220414314440312131130),
       (8, 0o314224230133311110443344340143123410443233440134133410421413340),
       (8, 0o322344130114433210432232140144434310134442410334324330113344310),
       (8, 0o142433410134342410224312320423144240411334240113433110442111140),
       (8, 0o333314430441434340142333410234331420141142310324334430144331210),
       (8, 0o131143410142334310344141430414312440221434120433314240444431340),
       (8, 0o433123440134241310121233310334414230433221340143424310141343410),
       (8, 0o414243340412333140344134130434122440123434310443314240133313410),
       (8, 0o342122430134233410134432310334414330444224340312344430143344110),
       (8, 0o413421340313131130441433140123443410223211220321343230331343230),
       (8, 0o431344140421133340113331210223231120334413230244333320113324410),
       (8, 0o343341130441423440331243430131131310124441310231221220213414320),
       (8, 0o414413340311441130144344110314441430233144120123434310131443210),
       (8, 0o142143410413444440133132110122413310144443210323412430144344210),
       (8, 0o433113440432411340413143340234112120241143320413114440341411130),
       (8, 0o313242430112334110414333140233322120132434310412333340144332110),
       (8, 0o143332210311423430143213110442331440123343410232222220323133330),
       (8, 0o211232320414133140433311140433424340143313310142333410133143410),
       (5, 0o114400010434000140430004340100044310),
       (6, 0o134430010413300340144004110340043430100334410),
       (8, 0o343413330324344430114433210414144140133134110343444330134313410),
       (8, 0o234314420143114310143344410443333440133113410434133340144433310),
       (8, 0o133334410143144310142413410143333410434312440434443340144134310),
       (8, 0o134433310314431330431444140131344310344341330143341410231434420),
       (8, 0o343324130144333410341333430134434410143231310444334440113343410),
       (8, 0o334344430431134340441434340122331410433411240334342330144333310),
       (8, 0o114334410424143140113234210411334140133313110344421330143333410),
       (8, 0o113443310314132130314433130144444110134414410313344330132344110),
       (8, 0o331144330131444310141321310443311440234441420314433330134234110),
       (8, 0o113234310411434140431333140314421330241341120424334440134341210),
       (8, 0o431314340414231340314441130143334110432124440314343330131432110),
       (8, 0o334144130131344310433414340313311330244433120144443410114134410),
       (8, 0o233334120331143330114423310414431140433314140344444330113243410),
       (8, 0o413314340314131130313443130143434110142113410434343440131442310),
       (8, 0o431334140314413330114311110424334140134344210434134340113134310),
       (8, 0o444313140311443430331144130423431340143141210343413430113443410),
       (8, 0o134331410214434320414344140433134140143344310131333410144413310),
       (8, 0o313134430411233140144333110344411430334324430134334310143344310),
       (8, 0o441413340143133410133341410144343310144113410233334420133434310),
       (8, 0o213114320313443130343413130143413410431143440134443310133141310),
       (8, 0o143344110341344430341133430143131410133431410334413330214313320)])
    (CycleCode.dead_cons dead104 <|
      CycleCode.dead_cons dead109 <|
      CycleCode.dead_cons dead324 <|
      CycleCode.dead_cons dead335 <|
      CycleCode.dead_cons dead354 <|
      CycleCode.dead_cons dead389 <|
      CycleCode.dead_cons dead458 <|
      CycleCode.dead_cons dead605 <|
      CycleCode.dead_cons dead719 <|
      CycleCode.dead_cons dead739 <|
      CycleCode.dead_cons dead867 <|
      CycleCode.dead_cons dead885 <|
      CycleCode.dead_cons dead911 <|
      CycleCode.dead_cons dead1019 <|
      CycleCode.dead_cons dead1187 <|
      CycleCode.dead_cons dead1384 <|
      CycleCode.dead_cons dead1426 <|
      CycleCode.dead_cons dead1510 <|
      CycleCode.dead_cons dead1546 <|
      CycleCode.dead_cons dead1611 <|
      CycleCode.dead_cons dead1634 <|
      CycleCode.dead_cons dead1692 <|
      CycleCode.dead_cons dead1742 <|
      CycleCode.dead_cons dead1891 <|
      CycleCode.dead_cons dead1927 <|
      CycleCode.dead_cons dead2073 <|
      CycleCode.dead_cons dead2088 <|
      CycleCode.dead_cons dead2109 <|
      CycleCode.dead_cons dead2131 <|
      CycleCode.dead_cons dead2136 <|
      CycleCode.dead_cons dead2147 <|
      CycleCode.dead_cons dead2175 <|
      CycleCode.dead_cons dead2194 <|
      CycleCode.dead_cons dead2213 <|
      CycleCode.dead_cons dead2273 <|
      CycleCode.dead_cons dead2294 <|
      CycleCode.dead_cons dead2295 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S4N0.RA1891
