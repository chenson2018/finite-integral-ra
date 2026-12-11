/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S4N0.RA1891.Base
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part91
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part422
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part497
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part576
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part588
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part612
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part674
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1098
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1176
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1178
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1200
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1214
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1240
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1307
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1367
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1403
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1437
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1533
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1538
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1550
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1583
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1611
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1706
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1868
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1875
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1876
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1879
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1880
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1881
public import Solution.Theory.Chunks9

/-!
# The refutation of $1891_{3013}$, part 1883
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S4N0.RA1891

open Cslib.RelationAlgebra

/-- The lemmas of part 1883. -/
def lemmas1883 : List CycleCode.ChunkLemma :=
  [⟨8, 0o444334340114433410314344130432334140144344310314332430133434110, 0, 1, 2, 4,
    [0x01063015278], [0]⟩,
   ⟨8, 0o411134340441433140343341430411311440143343110444331440133433410, 0, 1, 4, 2,
    [0x11784372610, 0x01062103458, 0x20335268701, 0x30526857301], [0, 1, 2, 0, 3]⟩,
   ⟨8, 0o411233340344334130441431440213124420113331110443343140134313410, 0, 1, 2, 3,
    [0x41025471068], [0]⟩,
   ⟨8, 0o431431440311343330144111110333441430123334310141413210343143430, 0, 1, 2, 1,
    [0x50150634782, 0x60176504382, 0x70076430528, 0x81102375486, 0x90057362408, 0xa0047253608],
    [0, 1, 2, 3, 4, 5]⟩,
   ⟨8, 0o222242220431143240131342310321421330244411220422431440123444210, 0, 1, 3, 3,
    [0xb0300128567, 0x81003651478], [0, 1]⟩,
   ⟨8, 0o334431130241134320134314410143341310341314430411333440414131140, 0, 1, 1, 2,
    [0xc0172146385, 0xd0012746358, 0xe1628713604, 0xf1076103428, 0x101171346285], [0, 1, 2, 3,
    4]⟩,
   ⟨8, 0o314443130344111130314434430313144130142414110333143430411312340, 0, 1, 1, 2,
    [0x110061475038, 0x71043251678, 0x80117546283, 0x91064537218, 0xa1024765318], [0, 1, 2, 0, 3,
    4]⟩,
   ⟨8, 0o131434210141433310144431410133141410134344310134343310123314310, 0, 1, 3, 2,
    [0x120364528713, 0x130783617254, 0x141273465810, 0x150037541268, 0x161175462381,
    0x171126347581, 0x181473482615, 0x191476482513, 0x1a1143576281], [0, 1, 2, 3, 4, 5, 6, 7, 8]⟩,
   ⟨8, 0o113413210331444130414433340411341140131144110333441330124331310, 0, 1, 4, 2,
    [0x120337548612, 0x130782316457], [0, 1]⟩,
   ⟨8, 0o433134440414332340414143140314314130432334140414314340142432110, 0, 1, 3, 3,
    [0x1b1423786415, 0x1c0000635148, 0x1d1552874163, 0x1e1551873624], [0, 1, 2, 3]⟩,
   ⟨8, 0o241212220144333410313141430243324120133133410412313340423433140, 0, 1, 3, 4,
    [0x1f0437186052, 0x200475281640, 0x211215026847, 0x220374658102, 0x231225417806,
    0x241220165847], [0, 0, 1, 1, 2, 3, 4, 5, 2, 4, 5]⟩]

/-- The networks of the lemmas of part 1883 are well formed and occur in no representation. -/
theorem dead1883 : ∀ p ∈ lemmas1883.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunkW _
    (auts := auts)
    (prev :=
      [lemmas91.map (fun l => (l.n, l.code)),
       lemmas422.map (fun l => (l.n, l.code)),
       lemmas497.map (fun l => (l.n, l.code)),
       lemmas576.map (fun l => (l.n, l.code)),
       lemmas588.map (fun l => (l.n, l.code)),
       lemmas612.map (fun l => (l.n, l.code)),
       lemmas674.map (fun l => (l.n, l.code)),
       lemmas1098.map (fun l => (l.n, l.code)),
       lemmas1176.map (fun l => (l.n, l.code)),
       lemmas1178.map (fun l => (l.n, l.code)),
       lemmas1200.map (fun l => (l.n, l.code)),
       lemmas1214.map (fun l => (l.n, l.code)),
       lemmas1240.map (fun l => (l.n, l.code)),
       lemmas1307.map (fun l => (l.n, l.code)),
       lemmas1367.map (fun l => (l.n, l.code)),
       lemmas1403.map (fun l => (l.n, l.code)),
       lemmas1437.map (fun l => (l.n, l.code)),
       lemmas1533.map (fun l => (l.n, l.code)),
       lemmas1538.map (fun l => (l.n, l.code)),
       lemmas1550.map (fun l => (l.n, l.code)),
       lemmas1583.map (fun l => (l.n, l.code)),
       lemmas1611.map (fun l => (l.n, l.code)),
       lemmas1706.map (fun l => (l.n, l.code)),
       lemmas1868.map (fun l => (l.n, l.code)),
       lemmas1875.map (fun l => (l.n, l.code)),
       lemmas1876.map (fun l => (l.n, l.code)),
       lemmas1879.map (fun l => (l.n, l.code)),
       lemmas1880.map (fun l => (l.n, l.code)),
       lemmas1881.map (fun l => (l.n, l.code))])
    (refs :=
      [(28, 5), (4, 9), (3, 5), (0, 26), (28, 11), (17, 17), (16, 7), (7, 6), (28, 12), (4, 8),
       (23, 7), (13, 14), (18, 6), (18, 7), (27, 19), (12, 20), (10, 5), (18, 8), (8, 1),
       (28, 14), (5, 4), (21, 11), (25, 6), (14, 20), (11, 18), (9, 19), (28, 15), (2, 21),
       (19, 26), (24, 22), (26, 23), (6, 6), (1, 6), (20, 20), (22, 31), (28, 19), (15, 18)])
    (imports :=
      [(8, 0o344133430331141430131424310443311340333311430443443340141233410),
       (8, 0o433112340311314330111343110433411140333131330442133340134443410),
       (8, 0o411413440342143130413441440143342110142113410343443430143432410),
       (8, 0o423314440144133210214423420144334110134114410344344330143234410),
       (8, 0o114334310313444130141334110443133440144341410324433430134314210),
       (8, 0o134132410334424330114234310341114130113344410232221120244313320),
       (8, 0o434142340331123330114244310432411140323414330112222210233443120),
       (8, 0o414433240113332110341314130341243430142331410423331440222122220),
       (8, 0o343132430143424410334213430412313340124344110212222220144134110),
       (8, 0o343411230443142440113323410313243130342113130421433440222222220),
       (8, 0o131314410334444330413441340431334140133143310314441330244433120),
       (7, 0o123432010433420240311403330141043110420341440202241220),
       (8, 0o314342330441324140334234430411131340112434110232221120234312320),
       (8, 0o413343240341342130434323440411131340122434110323431230222212220),
       (8, 0o243411320222411420134133210343442330111144410331113130431341340),
       (8, 0o411334240431311140334321330141131310142334410324131430221212220),
       (8, 0o133442410344324330114243410332144130122434310232222220244412320),
       (8, 0o143314210334442430431323340114234310311141130214434120222221120),
       (8, 0o414213140132131110413444340131122110123113310443341240311413430),
       (8, 0o322114230134141210314142330414314140331114130434414340121431310),
       (8, 0o311413230113143110312411130124443110134112210243444320123144410),
       (8, 0o441311140314312430144111110334234430132134310421114340212122220),
       (8, 0o411431340113323110341241130312443430121331110141222210233441420),
       (8, 0o314432130131124110133144310112441310423313140232212220214443320),
       (8, 0o311413430111143110243411120222341420313113230413442140343133130),
       (8, 0o111443310323141130241411220212443420311411130333442130431141340),
       (8, 0o111342410331144130413331340141331110324413430212431220244334120),
       (8, 0o341413330113441410334341130134443310143144310333434430131443310),
       (7, 0o224133020443120240133104410144013310430313440103214310),
       (8, 0o344313130441343440334114430433131340314134330443413140313114430),
       (8, 0o144133310434433440311334330134414110334341330413334340133344110),
       (8, 0o234431120222241320434144240134142310313324330411414140311413130),
       (8, 0o411221240331134130243411320414321440334213130431344340324134330),
       (8, 0o133434210341343330144423410443141440132334410124443310123212210),
       (8, 0o124222110431334240143334310414321440433233140442334340114333410),
       (8, 0o433141440413331340413433140233413120122433310411343240441342140),
       (8, 0o134443110343442330413424440113243110343443130323443430112223210)])
    (CycleCode.dead_cons dead91 <|
      CycleCode.dead_cons dead422 <|
      CycleCode.dead_cons dead497 <|
      CycleCode.dead_cons dead576 <|
      CycleCode.dead_cons dead588 <|
      CycleCode.dead_cons dead612 <|
      CycleCode.dead_cons dead674 <|
      CycleCode.dead_cons dead1098 <|
      CycleCode.dead_cons dead1176 <|
      CycleCode.dead_cons dead1178 <|
      CycleCode.dead_cons dead1200 <|
      CycleCode.dead_cons dead1214 <|
      CycleCode.dead_cons dead1240 <|
      CycleCode.dead_cons dead1307 <|
      CycleCode.dead_cons dead1367 <|
      CycleCode.dead_cons dead1403 <|
      CycleCode.dead_cons dead1437 <|
      CycleCode.dead_cons dead1533 <|
      CycleCode.dead_cons dead1538 <|
      CycleCode.dead_cons dead1550 <|
      CycleCode.dead_cons dead1583 <|
      CycleCode.dead_cons dead1611 <|
      CycleCode.dead_cons dead1706 <|
      CycleCode.dead_cons dead1868 <|
      CycleCode.dead_cons dead1875 <|
      CycleCode.dead_cons dead1876 <|
      CycleCode.dead_cons dead1879 <|
      CycleCode.dead_cons dead1880 <|
      CycleCode.dead_cons dead1881 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S4N0.RA1891
