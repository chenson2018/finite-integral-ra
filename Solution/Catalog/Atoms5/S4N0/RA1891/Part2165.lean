/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S4N0.RA1891.Base
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part76
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part340
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part379
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part449
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part485
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part613
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part712
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part736
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part786
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1155
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1256
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1280
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1677
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1891
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1993
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2029
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2034
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2045
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2050
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2056
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2060
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2112
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2128
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2135
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2150
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2153
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2163
public import Solution.Theory.Chunks9

/-!
# The refutation of $1891_{3013}$, part 2165
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S4N0.RA1891

open Cslib.RelationAlgebra

/-- The lemmas of part 2165. -/
def lemmas2165 : List CycleCode.ChunkLemma :=
  [⟨8, 0o341422330143134410332411430424343340211212220412344140334131130, 0, 1, 1, 3,
    [0x01608416357], [0]⟩,
   ⟨8, 0o144333310131242410134334310434331340124324310443434240132334410, 0, 1, 4, 3,
    [0x01608215043, 0x11367548201, 0x21200054810, 0x30245267810, 0x41164532180, 0x51372548610],
    [0, 1, 2, 2, 3, 4, 5]⟩,
   ⟨8, 0o433414340133433310241423320144443410324141430334344230133244310, 0, 1, 4, 3,
    [0x01608412073, 0x21200027810, 0x61336758410, 0x11356278401, 0x30272456810, 0x51364278510],
    [0, 1, 2, 1, 3, 4, 5]⟩,
   ⟨8, 0o344443330134144410332444330113344310213412120413443140134433110, 0, 1, 2, 3,
    [0x70618307465, 0x01305638172], [0, 1, 0]⟩,
   ⟨8, 0o141333110341342430314431430313431130144334110133443410112344310, 0, 1, 3, 2,
    [0x80010372458, 0x90436580147, 0xa0056470138, 0xb0263547801, 0xc0130567184, 0xd0314768053,
    0xe1110274385, 0xf1013740258, 0x101072431058], [0, 1, 2, 3, 4, 5, 6, 1, 7, 8]⟩,
   ⟨8, 0o211334320431341140334141330413331340144334110314413430131434110, 0, 1, 4, 2,
    [0x110415283746, 0x120274635801, 0x130234261857, 0x21300038275, 0x140781235467,
    0x151784126375], [0, 1, 2, 3, 4, 5]⟩,
   ⟨8, 0o431413440133442310434141340133143310313144330213413120142413110, 0, 1, 4, 4,
    [0x161567823415, 0x171563827451, 0x180161375482, 0x191638207465, 0x1a1638461572,
    0x140786475321, 0x130273426851, 0x21200074851, 0x1b1668347215, 0x1c1668724351, 0x1d1234721865,
    0x1e1262374851, 0x151783642715, 0x1f1272346851, 0x200101273486, 0x21200065843, 0x20400086731],
    [0, 1, 2, 3, 4, 5, 6, 7, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16]⟩,
   ⟨8, 0o434113140311113330131444110334311330434111340423144340113434210, 0, 1, 3, 2,
    [0xb0225437801, 0xd0313728045, 0x211150463781, 0x90452480137, 0xc0150427183, 0xa0042370158],
    [0, 1, 2, 3, 4, 5, 5]⟩]

/-- The networks of the lemmas of part 2165 are well formed and occur in no representation. -/
theorem dead2165 : ∀ p ∈ lemmas2165.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunkW _
    (auts := auts)
    (prev :=
      [lemmas76.map (fun l => (l.n, l.code)),
       lemmas340.map (fun l => (l.n, l.code)),
       lemmas379.map (fun l => (l.n, l.code)),
       lemmas449.map (fun l => (l.n, l.code)),
       lemmas485.map (fun l => (l.n, l.code)),
       lemmas613.map (fun l => (l.n, l.code)),
       lemmas712.map (fun l => (l.n, l.code)),
       lemmas736.map (fun l => (l.n, l.code)),
       lemmas786.map (fun l => (l.n, l.code)),
       lemmas1155.map (fun l => (l.n, l.code)),
       lemmas1256.map (fun l => (l.n, l.code)),
       lemmas1280.map (fun l => (l.n, l.code)),
       lemmas1677.map (fun l => (l.n, l.code)),
       lemmas1891.map (fun l => (l.n, l.code)),
       lemmas1993.map (fun l => (l.n, l.code)),
       lemmas2029.map (fun l => (l.n, l.code)),
       lemmas2034.map (fun l => (l.n, l.code)),
       lemmas2045.map (fun l => (l.n, l.code)),
       lemmas2050.map (fun l => (l.n, l.code)),
       lemmas2056.map (fun l => (l.n, l.code)),
       lemmas2060.map (fun l => (l.n, l.code)),
       lemmas2112.map (fun l => (l.n, l.code)),
       lemmas2128.map (fun l => (l.n, l.code)),
       lemmas2135.map (fun l => (l.n, l.code)),
       lemmas2150.map (fun l => (l.n, l.code)),
       lemmas2153.map (fun l => (l.n, l.code)),
       lemmas2163.map (fun l => (l.n, l.code))])
    (refs :=
      [(26, 10), (1, 21), (13, 5), (0, 29), (14, 23), (4, 11), (6, 2), (10, 5), (24, 22), (12, 8),
       (25, 20), (26, 7), (3, 27), (17, 28), (24, 23), (2, 29), (7, 2), (11, 7), (5, 31), (21, 5),
       (26, 11), (20, 9), (19, 12), (15, 17), (23, 25), (8, 14), (9, 21), (19, 11), (20, 12),
       (24, 26), (16, 0), (20, 11), (18, 28), (22, 31)])
    (imports :=
      [(7, 0o141332010333410430413201340414033140430343140302124330),
       (8, 0o114322310331444130133444310144331310134243410332444330134434310),
       (5, 0o114400010434000140430004340100044310),
       (8, 0o133434310414433340231443120144244310133341410344344330133423410),
       (8, 0o411233240134334110434141340124324310313334230413314140324433130),
       (8, 0o433114440341233330131443410343411330343121430324343430143443210),
       (8, 0o433412340311444330434343140323241330143144210332433430134423310),
       (8, 0o311334430221141120341431230334431430434311340334444330141344310),
       (8, 0o143134210413433440313143130314313130141343110334314430123431310),
       (8, 0o114443310312441130434344140323342330141444210333433430131431310),
       (8, 0o334341230412412340143314110133232410143443310421133440122123210),
       (8, 0o134112410133444310341344330114313410313141130322434130144433210),
       (8, 0o411344340321134130344131230142431410331414430234312320134341310),
       (8, 0o334214430141433310131434410123121310344141230344343430143314410),
       (8, 0o114432310413344140411234140144343110444331440312424430134334110),
       (8, 0o344113230443113440114344410314113130444114140333134430123414310),
       (8, 0o414413440111433110443444140331341430132143310443341340143432410),
       (8, 0o132443410423134340213132220113243110341413130123313410344321230),
       (8, 0o123143410343133230142143410314413430141412110423314440143441210),
       (8, 0o411413340133131110333431330444243340214113420143344110131324410),
       (8, 0o231132420341344330141331410341311430341331430312431430244331120),
       (8, 0o424313140414314240433314140414334340123133110443134240114133410),
       (8, 0o313443130413144140113323110442343140114413410433432140114234310),
       (8, 0o413341340443141140141233410143233410144411410341423430131324410),
       (8, 0o434131440131342310431334340313111330424331140431433240142314310),
       (8, 0o144314410231421420114334310312331130134144110434232340141334310),
       (8, 0o414143440113242110443144140313313430142423110433413440142432310),
       (8, 0o144333110131332410134144310144331310144334410233314420112434310),
       (8, 0o133441310433123340113443310443243140134413410411243340133424110),
       (8, 0o134114410144343310141344410233314420331131330144433310143431410),
       (8, 0o343411330414332440314413130144444110134134410231344320132144310),
       (8, 0o131314410443332340144411410433433440113134310234343120142143310),
       (8, 0o114314210231344120133444310413431340133133110434443340124443310),
       (8, 0o314443330443141140143134410133143410144413310443413440231314420)])
    (CycleCode.dead_cons dead76 <|
      CycleCode.dead_cons dead340 <|
      CycleCode.dead_cons dead379 <|
      CycleCode.dead_cons dead449 <|
      CycleCode.dead_cons dead485 <|
      CycleCode.dead_cons dead613 <|
      CycleCode.dead_cons dead712 <|
      CycleCode.dead_cons dead736 <|
      CycleCode.dead_cons dead786 <|
      CycleCode.dead_cons dead1155 <|
      CycleCode.dead_cons dead1256 <|
      CycleCode.dead_cons dead1280 <|
      CycleCode.dead_cons dead1677 <|
      CycleCode.dead_cons dead1891 <|
      CycleCode.dead_cons dead1993 <|
      CycleCode.dead_cons dead2029 <|
      CycleCode.dead_cons dead2034 <|
      CycleCode.dead_cons dead2045 <|
      CycleCode.dead_cons dead2050 <|
      CycleCode.dead_cons dead2056 <|
      CycleCode.dead_cons dead2060 <|
      CycleCode.dead_cons dead2112 <|
      CycleCode.dead_cons dead2128 <|
      CycleCode.dead_cons dead2135 <|
      CycleCode.dead_cons dead2150 <|
      CycleCode.dead_cons dead2153 <|
      CycleCode.dead_cons dead2163 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S4N0.RA1891
