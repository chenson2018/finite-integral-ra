/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S4N0.RA1891.Base
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part310
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part774
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part791
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part820
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part969
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1170
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1521
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1522
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1523
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1589
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1862
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1891
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1963
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2186
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2199
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2234
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2239
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2241
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2254
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2258
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2271
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2288
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2299
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2315
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2348
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2351
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2363
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2406
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2408
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2420
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2436
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2447
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2460
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2498
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2515
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2524
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2540
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2550
public import Solution.Theory.Chunks9

/-!
# The refutation of $1891_{3013}$, part 2551
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S4N0.RA1891

open Cslib.RelationAlgebra

/-- The lemmas of part 2551. -/
def lemmas2551 : List CycleCode.ChunkLemma :=
  [⟨8, 0o244313220113434410243344120413433440143143110133333410324443330, 0, 1, 4, 4,
    [0x01303108526, 0x11200056821, 0x20573860512, 0x31576810523, 0x40658760312, 0x50565870312,
    0x60376308521, 0x70153071286], [0, 1, 1, 2, 3, 2, 4, 5, 3, 6, 7]⟩,
   ⟨8, 0o134334310331443330411324340413131140431341140344433330333211430, 0, 1, 4, 4,
    [0x11200067840, 0x11300078652, 0x01302018647, 0x80114063287], [0, 1, 2, 1, 3, 2, 1]⟩,
   ⟨8, 0o414334440114333110434234140311334330434334140414321340143334110, 0, 1, 3, 4,
    [0x91100367081, 0x00103762180, 0x10400082365, 0xa0010756438, 0xb1002671438, 0xc1064071538,
    0xd0113025687, 0xe1131546087, 0xf1460283517, 0x101053026478, 0x110054631078, 0x120046521038,
    0x130000257038, 0x140573802465, 0x151135021487], [0, 1, 0, 2, 3, 0, 4, 1, 5, 6, 7, 8, 9, 6,
    10, 0, 0, 0, 11, 12, 0, 12, 13, 14, 14]⟩,
   ⟨8, 0o433111440432143340411333340124412110421111240421434240143341210, 0, 1, 4, 3,
    [0x160027560148, 0x91100654180, 0x171781504326, 0x180454180326, 0x00106457081, 0x191658430612,
    0x1a0618465270, 0x1b0780564217, 0x1c1213045862, 0x1d1506843571], [0, 0, 1, 1, 1, 2, 2, 3, 3,
    3, 4, 5, 6, 7, 1, 1, 1, 8, 8, 4, 9, 6, 7]⟩,
   ⟨8, 0o114414310311314130344234130342441430324134430134122210134344310, 0, 1, 4, 4,
    [0x1e1045026318, 0x1f1174025381, 0x00104302587, 0x201105342187, 0x00103405287], [0, 1, 2, 3,
    4]⟩,
   ⟨8, 0o413132440343323130341143430142313410132331410242212320143432410, 0, 1, 3, 3,
    [0x211005726418, 0x01106402785, 0x01104607285], [0, 1, 2]⟩,
   ⟨8, 0o334114230431142340433324340333211330423113340414433240122223110, 0, 1, 3, 3,
    [0x211012675408, 0x01104516782, 0x01105417682], [0, 1, 2]⟩,
   ⟨8, 0o431143240341342330444421440213111420134434110323443330122214210, 0, 1, 4, 4,
    [0x210014276508, 0x00105612784, 0x00106517284], [0, 1, 2]⟩,
   ⟨8, 0o132141310412341340114342110444312140124434410331434230131434310, 0, 1, 4, 4,
    [0x131000154028, 0x00505826140], [0, 0, 1]⟩,
   ⟨8, 0o331342430431433340413311340134431110423443340432334240143143310, 0, 1, 4, 3,
    [0x90100246081, 0x01102645180, 0x221061037428, 0x230400087650, 0x241556820174, 0x250014205768,
    0x260446083215], [0, 0, 1, 1, 2, 3, 4, 5, 6, 3]⟩]

/-- The networks of the lemmas of part 2551 are well formed and occur in no representation. -/
theorem dead2551 : ∀ p ∈ lemmas2551.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunkW _
    (auts := auts)
    (prev :=
      [lemmas310.map (fun l => (l.n, l.code)),
       lemmas774.map (fun l => (l.n, l.code)),
       lemmas791.map (fun l => (l.n, l.code)),
       lemmas820.map (fun l => (l.n, l.code)),
       lemmas969.map (fun l => (l.n, l.code)),
       lemmas1170.map (fun l => (l.n, l.code)),
       lemmas1521.map (fun l => (l.n, l.code)),
       lemmas1522.map (fun l => (l.n, l.code)),
       lemmas1523.map (fun l => (l.n, l.code)),
       lemmas1589.map (fun l => (l.n, l.code)),
       lemmas1862.map (fun l => (l.n, l.code)),
       lemmas1891.map (fun l => (l.n, l.code)),
       lemmas1963.map (fun l => (l.n, l.code)),
       lemmas2186.map (fun l => (l.n, l.code)),
       lemmas2199.map (fun l => (l.n, l.code)),
       lemmas2234.map (fun l => (l.n, l.code)),
       lemmas2239.map (fun l => (l.n, l.code)),
       lemmas2241.map (fun l => (l.n, l.code)),
       lemmas2254.map (fun l => (l.n, l.code)),
       lemmas2258.map (fun l => (l.n, l.code)),
       lemmas2271.map (fun l => (l.n, l.code)),
       lemmas2288.map (fun l => (l.n, l.code)),
       lemmas2299.map (fun l => (l.n, l.code)),
       lemmas2315.map (fun l => (l.n, l.code)),
       lemmas2348.map (fun l => (l.n, l.code)),
       lemmas2351.map (fun l => (l.n, l.code)),
       lemmas2363.map (fun l => (l.n, l.code)),
       lemmas2406.map (fun l => (l.n, l.code)),
       lemmas2408.map (fun l => (l.n, l.code)),
       lemmas2420.map (fun l => (l.n, l.code)),
       lemmas2436.map (fun l => (l.n, l.code)),
       lemmas2447.map (fun l => (l.n, l.code)),
       lemmas2460.map (fun l => (l.n, l.code)),
       lemmas2498.map (fun l => (l.n, l.code)),
       lemmas2515.map (fun l => (l.n, l.code)),
       lemmas2524.map (fun l => (l.n, l.code)),
       lemmas2540.map (fun l => (l.n, l.code)),
       lemmas2550.map (fun l => (l.n, l.code))])
    (refs :=
      [(37, 0), (11, 5), (35, 4), (28, 5), (17, 15), (15, 26), (21, 20), (23, 4), (18, 27),
       (34, 0), (4, 20), (27, 13), (4, 21), (24, 16), (13, 5), (30, 20), (10, 27), (12, 16),
       (2, 22), (36, 0), (26, 23), (20, 27), (14, 25), (3, 20), (0, 9), (1, 24), (25, 12),
       (16, 30), (19, 24), (22, 24), (8, 31), (6, 14), (9, 10), (7, 2), (5, 2), (33, 0), (31, 19),
       (29, 20), (32, 7)])
    (imports :=
      [(7, 0o344314030434140440334304330411034340410114140304431130),
       (5, 0o114400010434000140430004340100044310),
       (8, 0o312243130133441110341442330413423440433441140333443330111443310),
       (8, 0o214231420443134140334314430441323340344314430431331440144134310),
       (8, 0o341443330114144410223311120433444240333413330413433340134143110),
       (8, 0o112433410344433130441442440233144420333341330413343340143413110),
       (8, 0o232141320341143330334142430443311340344414430331413430133434310),
       (8, 0o444333140334133430233444320314234330143313110443344440113423410),
       (8, 0o334334430134144310314434330143134110433314440334443330144313310),
       (6, 0o343140030341400430313003430410011140300443130),
       (8, 0o142313410433343440144332310143133410144134410343433430143314410),
       (8, 0o143143410443131440341313430334413430143411310433334440141143310),
       (8, 0o143413310431343440314343330314441130243134120423434440133443210),
       (8, 0o314234430443433140133344410431323340121343310144331210143431410),
       (8, 0o444334440214133420314214130142334110433314440434322340143133310),
       (8, 0o441314340143413410133341410433133340444143340214133420333414130),
       (8, 0o443131340333444430144343310414113440133344110321434330134413210),
       (8, 0o413231240131344110433443340343321330144333410431443440124434310),
       (8, 0o141133410133341410423321340414213240134333110433434340141224310),
       (6, 0o431430040133400310431001340430043340100341310),
       (8, 0o314344130344343130331444430133334310134431310144443310113434410),
       (8, 0o433444440432331340114433310314442130133434110234344320141343310),
       (8, 0o111242110344133130433441440343324330144413410432343440113434310),
       (8, 0o413123440413233140431133140312413330124221110323312230143344210),
       (8, 0o431311440414123340312441130424434140123112210421244240143443210),
       (8, 0o331434130123143310134321210122343310412314240314432130313232130),
       (8, 0o344341130134414410342344330414334440133442110121134310414433240),
       (8, 0o443143340334214430441333340314414430243421120413134440134343110),
       (8, 0o213443320111423110343423130314241430131443110433244340133221310),
       (8, 0o433143140142333310143443410134312410112433310443344140113432410),
       (8, 0o433142140434321340433133340441114340112433410212211120311312130),
       (8, 0o341134330334412430443311340341114430312343430124131110332112230),
       (8, 0o433413440343211330442133440321343430141122210333111430441331340),
       (8, 0o333441430114413310434213140432144340321444330211122220443111140),
       (8, 0o441443340122334410433431240413442340131433110443343340134341410),
       (5, 0o114400010334000130430004340100044310),
       (8, 0o314144330134444110334214330433414340133444310234423320134143310),
       (8, 0o441323340344133430334441430143434310341214430313343430133441110),
       (8, 0o343134430311434430433113140343111330421343440434313240344111330)])
    (CycleCode.dead_cons dead310 <|
      CycleCode.dead_cons dead774 <|
      CycleCode.dead_cons dead791 <|
      CycleCode.dead_cons dead820 <|
      CycleCode.dead_cons dead969 <|
      CycleCode.dead_cons dead1170 <|
      CycleCode.dead_cons dead1521 <|
      CycleCode.dead_cons dead1522 <|
      CycleCode.dead_cons dead1523 <|
      CycleCode.dead_cons dead1589 <|
      CycleCode.dead_cons dead1862 <|
      CycleCode.dead_cons dead1891 <|
      CycleCode.dead_cons dead1963 <|
      CycleCode.dead_cons dead2186 <|
      CycleCode.dead_cons dead2199 <|
      CycleCode.dead_cons dead2234 <|
      CycleCode.dead_cons dead2239 <|
      CycleCode.dead_cons dead2241 <|
      CycleCode.dead_cons dead2254 <|
      CycleCode.dead_cons dead2258 <|
      CycleCode.dead_cons dead2271 <|
      CycleCode.dead_cons dead2288 <|
      CycleCode.dead_cons dead2299 <|
      CycleCode.dead_cons dead2315 <|
      CycleCode.dead_cons dead2348 <|
      CycleCode.dead_cons dead2351 <|
      CycleCode.dead_cons dead2363 <|
      CycleCode.dead_cons dead2406 <|
      CycleCode.dead_cons dead2408 <|
      CycleCode.dead_cons dead2420 <|
      CycleCode.dead_cons dead2436 <|
      CycleCode.dead_cons dead2447 <|
      CycleCode.dead_cons dead2460 <|
      CycleCode.dead_cons dead2498 <|
      CycleCode.dead_cons dead2515 <|
      CycleCode.dead_cons dead2524 <|
      CycleCode.dead_cons dead2540 <|
      CycleCode.dead_cons dead2550 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S4N0.RA1891
