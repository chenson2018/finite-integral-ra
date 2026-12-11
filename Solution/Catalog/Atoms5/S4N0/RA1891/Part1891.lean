/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S4N0.RA1891.Base
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part439
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part447
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part560
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1084
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1349
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1411
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1474
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1482
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1486
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1531
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1569
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1570
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1695
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1732
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1751
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1807
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1832
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1890
public import Solution.Theory.Chunks9

/-!
# The refutation of $1891_{3013}$, part 1891
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S4N0.RA1891

open Cslib.RelationAlgebra

/-- The lemmas of part 1891. -/
def lemmas1891 : List CycleCode.ChunkLemma :=
  [⟨8, 0o433314440311223330113343110443431140213123420434233140143443310, 0, 1, 3, 3,
    [0x01500805127, 0x10520876154], [0, 1]⟩,
   ⟨8, 0o444133340132314410144434310314312430234334120243144320134334410, 0, 1, 4, 4,
    [0x00500805137, 0x20301278354, 0x11530872154], [0, 1, 2, 2]⟩,
   ⟨8, 0o341313430112223410434311140431132340143124310433231440343113330, 0, 1, 4, 4,
    [0x31557820613, 0x41047051238, 0x50500823750, 0x01300308527], [0, 1, 2, 3]⟩,
   ⟨8, 0o443331240334132430113413310424234140232313220131344310222122320, 0, 1, 3, 3,
    [0x60785731406, 0x70441387560, 0x81272610853, 0x91016457308, 0x01500876145, 0xa0437685421,
    0xb1470186253, 0xc1668017253, 0xd0174615380, 0xe1300718654, 0xf1367218403, 0x101678061253],
    [0, 1, 2, 3, 4, 0, 5, 1, 6, 4, 7, 3, 4, 0, 8, 9, 10, 4, 11, 10, 9]⟩,
   ⟨8, 0o434132240413344340434134140414413340431334140332414330124341310, 0, 1, 3, 4,
    [0x50300628430, 0x01200023815, 0x110407185364, 0x121351068324, 0x130317528346, 0x140628503146,
    0x151628564130], [0, 1, 2, 3, 4, 5, 6]⟩,
   ⟨5, 0o114400010434000140430004340100044310, 0, 1, 3, 3, [0x160400453210, 0x51200234510,
    0xe0100104352, 0x00000413025, 0xe0100014253, 0x00000402135], [0, 1, 2, 3, 4, 5]⟩]

/-- The networks of the lemmas of part 1891 are well formed and occur in no representation. -/
theorem dead1891 : ∀ p ∈ lemmas1891.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunkW _
    (auts := auts)
    (prev :=
      [lemmas439.map (fun l => (l.n, l.code)),
       lemmas447.map (fun l => (l.n, l.code)),
       lemmas560.map (fun l => (l.n, l.code)),
       lemmas1084.map (fun l => (l.n, l.code)),
       lemmas1349.map (fun l => (l.n, l.code)),
       lemmas1411.map (fun l => (l.n, l.code)),
       lemmas1474.map (fun l => (l.n, l.code)),
       lemmas1482.map (fun l => (l.n, l.code)),
       lemmas1486.map (fun l => (l.n, l.code)),
       lemmas1531.map (fun l => (l.n, l.code)),
       lemmas1569.map (fun l => (l.n, l.code)),
       lemmas1570.map (fun l => (l.n, l.code)),
       lemmas1695.map (fun l => (l.n, l.code)),
       lemmas1732.map (fun l => (l.n, l.code)),
       lemmas1751.map (fun l => (l.n, l.code)),
       lemmas1807.map (fun l => (l.n, l.code)),
       lemmas1832.map (fun l => (l.n, l.code)),
       lemmas1890.map (fun l => (l.n, l.code))])
    (refs :=
      [(17, 0), (4, 22), (6, 2), (0, 31), (3, 26), (15, 0), (10, 31), (11, 0), (2, 3), (7, 16),
       (12, 28), (2, 4), (2, 5), (8, 9), (16, 0), (2, 7), (2, 6), (5, 21), (5, 20), (9, 21),
       (13, 12), (1, 14), (14, 3)])
    (imports :=
      [(6, 0o414140040314300130444004140330014430100434310),
       (8, 0o311243430343144130313441430443323140231413420333443330144431310),
       (8, 0o143443310234344420312413330314444130133432110433444340134143310),
       (8, 0o333114430113444310431313140423113340444141240224433420344114230),
       (8, 0o113143210334144130144433310434314440333414330143444310124333410),
       (6, 0o311340030114300110333001130440034340100433410),
       (8, 0o311313230414113140313241130342434130423113440233122220223443320),
       (8, 0o443313240331432430131423310132331310442141340313342430222232120),
       (8, 0o431213440114142310422431140243424220412112440423443140142342210),
       (8, 0o433142440443321340143213410311413430421433140212221220441141140),
       (8, 0o341142330414331440133131110332314330134433310242312320131334410),
       (8, 0o211343420242412120441341440124232410143441210423134440142423210),
       (8, 0o224314320441242240224124420113431210434124140424413340132244210),
       (8, 0o341431230341412430334121430433241340141344310121113410322221230),
       (6, 0o143340010443300440131003410440033340100431410),
       (8, 0o314142330411424140132424110432411340142442310232242420234242320),
       (8, 0o123143410424342240224123220414314240134434110423414340142234210),
       (8, 0o213314420213144120413443140141333110344113430344441430144434410),
       (8, 0o143143310133443410341433330444113440314441430333444130133314310),
       (8, 0o213434420331144130443443340141341410431313440434441340144431310),
       (8, 0o143431310434433440331443330114444310343341130441344440133443410),
       (8, 0o334143430114344310331444130134314310333431330413444340144433110),
       (6, 0o311440030113300110434001140430043340100434310)])
    (CycleCode.dead_cons dead439 <|
      CycleCode.dead_cons dead447 <|
      CycleCode.dead_cons dead560 <|
      CycleCode.dead_cons dead1084 <|
      CycleCode.dead_cons dead1349 <|
      CycleCode.dead_cons dead1411 <|
      CycleCode.dead_cons dead1474 <|
      CycleCode.dead_cons dead1482 <|
      CycleCode.dead_cons dead1486 <|
      CycleCode.dead_cons dead1531 <|
      CycleCode.dead_cons dead1569 <|
      CycleCode.dead_cons dead1570 <|
      CycleCode.dead_cons dead1695 <|
      CycleCode.dead_cons dead1732 <|
      CycleCode.dead_cons dead1751 <|
      CycleCode.dead_cons dead1807 <|
      CycleCode.dead_cons dead1832 <|
      CycleCode.dead_cons dead1890 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S4N0.RA1891
