/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S4N0.RA1891.Base
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part134
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part229
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part287
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part378
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part409
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part507
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part616
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part668
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part723
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part780
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part881
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part962
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1143
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1392
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1414
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1658
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1891
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1926
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1991
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2023
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2059
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2096
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2111
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2116
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2121
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2126
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2136
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2137
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2139
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2149
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2155
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2163
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2164
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2171
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2174
public import Solution.Theory.Chunks9

/-!
# The refutation of $1891_{3013}$, part 2175
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S4N0.RA1891

open Cslib.RelationAlgebra

/-- The lemmas of part 2175. -/
def lemmas2175 : List CycleCode.ChunkLemma :=
  [⟨6, 0o134430010413300340144004110340043430100334410, 0, 1, 4, 2, [0x01606432051,
    0x11101320465, 0x21002314056, 0x31002015436, 0x41101032465, 0x51002053416], [0, 1, 2, 3, 4,
    5]⟩,
   ⟨8, 0o143142310132334410313433330141412110332433430412341340334342130, 0, 1, 4, 4,
    [0x60327108465], [0]⟩,
   ⟨8, 0o133444110343432330143433410133243410321443330124343210112321210, 0, 1, 4, 4,
    [0x71270216854, 0x81658234170, 0x60373168245, 0x91256734821, 0xa0527861054, 0xb1340758612],
    [0, 1, 2, 1, 0, 3, 4, 5]⟩,
   ⟨8, 0o433413140441213340134243410424341340134124210423124340413434240, 0, 1, 3, 3,
    [0xc1104673285, 0xd0104315687, 0x61371508463, 0xe0668350472], [0, 1, 2, 3]⟩,
   ⟨8, 0o133414310331443330443413340133441410323143330144443210333143430, 0, 1, 4, 4,
    [0x60351308427, 0xf0217462805, 0x100441387650, 0x110043120758, 0x121780427531, 0x131212346850,
    0x140237124805, 0xd1104713285], [0, 0, 1, 2, 3, 4, 3, 5, 6, 7]⟩,
   ⟨8, 0o441331340124433410134411210422334340144344210311342430133134110, 0, 1, 4, 3,
    [0x151648321765, 0x160100001583, 0x170261754832, 0x161100010786, 0x181263205871], [0, 1, 1, 1,
    1, 2, 3, 4]⟩,
   ⟨8, 0o124143410143443210112244410331313130442442340313421430443432140, 0, 1, 3, 3,
    [0x61343018276, 0xc1112746580, 0xd0112630784, 0xe0678601245], [0, 1, 2, 3]⟩,
   ⟨8, 0o434413140411243340432134140313441330111122110423413140413341240, 0, 1, 3, 3,
    [0xc1105674281, 0x190786520713, 0x1a0140273685, 0x170260742815, 0x151628150764,
    0xe0668410572], [0, 1, 2, 3, 4, 5]⟩,
   ⟨8, 0o414134340134431110421244340411314240134341110424321340431434240, 0, 1, 3, 3,
    [0x1b1554861073], [0]⟩,
   ⟨8, 0o441314340343413430441311440123433410111141210244133120433141440, 0, 1, 3, 3,
    [0x1c1327168405, 0x1d0007154368, 0x1b1526851074, 0x1e1678214650], [0, 1, 2, 2, 3]⟩,
   ⟨8, 0o424331440113343210423124140433233240134333310411413340343224130, 0, 1, 4, 4,
    [0x60370418623, 0x1f1416487532, 0x200787415602, 0x210353608417, 0x221337108265,
    0x230315708436, 0x121781623740, 0x140243026817, 0x110064021378, 0xd1116304287], [0, 1, 2, 3,
    4, 5, 6, 7, 8, 9]⟩,
   ⟨8, 0o433414340412331340413423140441442140331133430424341340131241210, 0, 1, 4, 4,
    [0x241172351084, 0x251628370541, 0x61326378541, 0x261027350148, 0x271618034527,
    0x280157230184, 0x290075023148, 0x2a0363428715, 0x2b1327638514, 0x2c0332058714,
    0x2d1200345872], [0, 1, 1, 2, 3, 4, 5, 5, 6, 6, 7, 8, 9, 10]⟩]

/-- The networks of the lemmas of part 2175 are well formed and occur in no representation. -/
theorem dead2175 : ∀ p ∈ lemmas2175.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunkW _
    (auts := auts)
    (prev :=
      [lemmas134.map (fun l => (l.n, l.code)),
       lemmas229.map (fun l => (l.n, l.code)),
       lemmas287.map (fun l => (l.n, l.code)),
       lemmas378.map (fun l => (l.n, l.code)),
       lemmas409.map (fun l => (l.n, l.code)),
       lemmas507.map (fun l => (l.n, l.code)),
       lemmas616.map (fun l => (l.n, l.code)),
       lemmas668.map (fun l => (l.n, l.code)),
       lemmas723.map (fun l => (l.n, l.code)),
       lemmas780.map (fun l => (l.n, l.code)),
       lemmas881.map (fun l => (l.n, l.code)),
       lemmas962.map (fun l => (l.n, l.code)),
       lemmas1143.map (fun l => (l.n, l.code)),
       lemmas1392.map (fun l => (l.n, l.code)),
       lemmas1414.map (fun l => (l.n, l.code)),
       lemmas1658.map (fun l => (l.n, l.code)),
       lemmas1891.map (fun l => (l.n, l.code)),
       lemmas1926.map (fun l => (l.n, l.code)),
       lemmas1991.map (fun l => (l.n, l.code)),
       lemmas2023.map (fun l => (l.n, l.code)),
       lemmas2059.map (fun l => (l.n, l.code)),
       lemmas2096.map (fun l => (l.n, l.code)),
       lemmas2111.map (fun l => (l.n, l.code)),
       lemmas2116.map (fun l => (l.n, l.code)),
       lemmas2121.map (fun l => (l.n, l.code)),
       lemmas2126.map (fun l => (l.n, l.code)),
       lemmas2136.map (fun l => (l.n, l.code)),
       lemmas2137.map (fun l => (l.n, l.code)),
       lemmas2139.map (fun l => (l.n, l.code)),
       lemmas2149.map (fun l => (l.n, l.code)),
       lemmas2155.map (fun l => (l.n, l.code)),
       lemmas2163.map (fun l => (l.n, l.code)),
       lemmas2164.map (fun l => (l.n, l.code)),
       lemmas2171.map (fun l => (l.n, l.code)),
       lemmas2174.map (fun l => (l.n, l.code))])
    (refs :=
      [(32, 3), (29, 28), (31, 10), (33, 3), (31, 3), (34, 0), (34, 1), (30, 27), (5, 1), (2, 5),
       (30, 28), (6, 28), (20, 29), (28, 21), (12, 24), (18, 3), (9, 8), (21, 17), (13, 11),
       (0, 8), (7, 20), (34, 6), (16, 5), (1, 30), (17, 29), (10, 28), (11, 24), (34, 5), (3, 26),
       (4, 22), (3, 28), (23, 12), (8, 0), (22, 19), (8, 1), (31, 8), (19, 19), (24, 11),
       (25, 14), (14, 5), (25, 15), (19, 20), (12, 17), (27, 20), (26, 15), (15, 7)])
    (imports :=
      [(7, 0o112332010314140130134302110334034330410314340302434130),
       (7, 0o341423030133140410312301330434043140410212340103434110),
       (7, 0o141332010333410430413201340414033140430343140302124330),
       (7, 0o343114030144330410343203430143014410310133430104323110),
       (7, 0o134423010334340330131404310143044310410231440103443110),
       (7, 0o331144030434130340413301340331014130440413340204331420),
       (8, 0o441143340234314420341341330444314440113431410333134130134433310),
       (8, 0o133144410212342320131443110433412340143431310134443410142443310),
       (8, 0o443134440131323410441323340123111410442331240314233430143212110),
       (8, 0o443114340143134410344333430114213410344114130334334430134324310),
       (8, 0o444123340214133420144314110323414430143214210323333430133143210),
       (8, 0o241334420143212410441331440143433410133321410434133340142343310),
       (8, 0o441324340343211430312131430312433130134222110134112310431344340),
       (8, 0o344433130441413440331444430213341320433341140443143340213433420),
       (8, 0o114344210433123140344414330413433440312414130324243130123142210),
       (8, 0o434143440311333330331444130413311340143431110423343440143433210),
       (8, 0o311334430244443120441431440332434430133341310334442330143343310),
       (8, 0o133434110233444320134443310413343340314344130334443130114434310),
       (8, 0o314113330334144130443144340144114410433113440333414330234413320),
       (8, 0o124333410443443240113344410413333140144343110233433420143434310),
       (8, 0o423143440413133240134343110334313330144414310423334440143434210),
       (8, 0o432212140414113340134342110443324340143114410332133430113433310),
       (5, 0o114400010434000140430004340100044310),
       (8, 0o341214430142343410411331440143422110342131430324433430143342210),
       (8, 0o334113430134143310133444310134114310433113340343444330143413410),
       (8, 0o411323440423441140233131220214133320141243110343414430141311410),
       (8, 0o414314440211333120112324110441331140133132410144331310143233410),
       (8, 0o341231230141433410144311410413321440334344130431333340123134310),
       (8, 0o123123110333143230144343310134413410142214310333434430113442310),
       (8, 0o341413330441344440331131430443241340144131410343413430134324410),
       (8, 0o313133430441124140223133420414311240333313130443214340144333410),
       (8, 0o343114330113144410333343130224113320244113220244434420134414410),
       (8, 0o114134210412443140341234130143412410123341410334423230123343310),
       (8, 0o212141220341433130331442430423411340143441210341343430123443410),
       (8, 0o443114240131432410433313340314211330242143120444334440122122410),
       (8, 0o113433410222421120434343240424342340113344210413234140341433130),
       (8, 0o134344410443213340141134410322333430131421210334112330143331310),
       (8, 0o141243310143223410311341430444323140231421420333234330133431310),
       (8, 0o144233110344344430114334410233124120133334310133433310114313310),
       (8, 0o314133330331214130132244310314311330334322130443124340134434410),
       (8, 0o331241430143433310324141430134423210144444310411314440243444120),
       (8, 0o331443330231442320211441320344141130344441430143444410232414420),
       (8, 0o213143420431431140423143340214311220142443110433314440441432340),
       (8, 0o144243310334434430213414320114324110232443120333344330134132310),
       (8, 0o311343430232144120243141320134432410141413310433414440144441310),
       (7, 0o132342010314340330314302130144034110420434440102434210)])
    (CycleCode.dead_cons dead134 <|
      CycleCode.dead_cons dead229 <|
      CycleCode.dead_cons dead287 <|
      CycleCode.dead_cons dead378 <|
      CycleCode.dead_cons dead409 <|
      CycleCode.dead_cons dead507 <|
      CycleCode.dead_cons dead616 <|
      CycleCode.dead_cons dead668 <|
      CycleCode.dead_cons dead723 <|
      CycleCode.dead_cons dead780 <|
      CycleCode.dead_cons dead881 <|
      CycleCode.dead_cons dead962 <|
      CycleCode.dead_cons dead1143 <|
      CycleCode.dead_cons dead1392 <|
      CycleCode.dead_cons dead1414 <|
      CycleCode.dead_cons dead1658 <|
      CycleCode.dead_cons dead1891 <|
      CycleCode.dead_cons dead1926 <|
      CycleCode.dead_cons dead1991 <|
      CycleCode.dead_cons dead2023 <|
      CycleCode.dead_cons dead2059 <|
      CycleCode.dead_cons dead2096 <|
      CycleCode.dead_cons dead2111 <|
      CycleCode.dead_cons dead2116 <|
      CycleCode.dead_cons dead2121 <|
      CycleCode.dead_cons dead2126 <|
      CycleCode.dead_cons dead2136 <|
      CycleCode.dead_cons dead2137 <|
      CycleCode.dead_cons dead2139 <|
      CycleCode.dead_cons dead2149 <|
      CycleCode.dead_cons dead2155 <|
      CycleCode.dead_cons dead2163 <|
      CycleCode.dead_cons dead2164 <|
      CycleCode.dead_cons dead2171 <|
      CycleCode.dead_cons dead2174 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S4N0.RA1891
