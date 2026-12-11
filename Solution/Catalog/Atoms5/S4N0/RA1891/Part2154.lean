/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S4N0.RA1891.Base
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part736
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part768
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1096
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1113
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1137
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1214
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1362
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1433
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1469
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1474
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1479
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1500
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1591
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1865
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1891
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1946
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1985
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2058
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2116
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2123
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2149
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2151
public import Solution.Theory.Chunks9

/-!
# The refutation of $1891_{3013}$, part 2154
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S4N0.RA1891

open Cslib.RelationAlgebra

/-- The lemmas of part 2154. -/
def lemmas2154 : List CycleCode.ChunkLemma :=
  [⟨8, 0o314144430133414110424434340113113210423444140234143220344313330, 0, 1, 4, 3,
    [0x01618425670, 0x10243671805, 0x21416487350, 0x31527854316, 0x40356748012, 0x50618247650,
    0x61147031586], [0, 1, 0, 2, 3, 4, 5, 6]⟩,
   ⟨8, 0o441314340331231430412231340421331140134122210324321330331334230, 0, 1, 4, 4,
    [0x41363048751, 0x71235706814, 0x80470683541], [0, 1, 2]⟩,
   ⟨8, 0o313413430314414130444433140322444430231144220213142320144341110, 0, 1, 4, 4,
    [0x90203257816, 0xa1638260157, 0xb1787230561, 0xc0628035716, 0xd0400084530, 0xe0658072316,
    0xf1315308627, 0x100020637158, 0x110272053816, 0x121001762538, 0x131056231078, 0x141608203745,
    0x151116052783, 0x160036012578, 0x170130127586], [0, 1, 2, 0, 3, 4, 5, 6, 7, 6, 8, 4, 9, 10,
    11, 12, 9, 4, 13, 14]⟩]

/-- The networks of the lemmas of part 2154 are well formed and occur in no representation. -/
theorem dead2154 : ∀ p ∈ lemmas2154.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunkW _
    (auts := auts)
    (prev :=
      [lemmas736.map (fun l => (l.n, l.code)),
       lemmas768.map (fun l => (l.n, l.code)),
       lemmas1096.map (fun l => (l.n, l.code)),
       lemmas1113.map (fun l => (l.n, l.code)),
       lemmas1137.map (fun l => (l.n, l.code)),
       lemmas1214.map (fun l => (l.n, l.code)),
       lemmas1362.map (fun l => (l.n, l.code)),
       lemmas1433.map (fun l => (l.n, l.code)),
       lemmas1469.map (fun l => (l.n, l.code)),
       lemmas1474.map (fun l => (l.n, l.code)),
       lemmas1479.map (fun l => (l.n, l.code)),
       lemmas1500.map (fun l => (l.n, l.code)),
       lemmas1591.map (fun l => (l.n, l.code)),
       lemmas1865.map (fun l => (l.n, l.code)),
       lemmas1891.map (fun l => (l.n, l.code)),
       lemmas1946.map (fun l => (l.n, l.code)),
       lemmas1985.map (fun l => (l.n, l.code)),
       lemmas2058.map (fun l => (l.n, l.code)),
       lemmas2116.map (fun l => (l.n, l.code)),
       lemmas2123.map (fun l => (l.n, l.code)),
       lemmas2149.map (fun l => (l.n, l.code)),
       lemmas2151.map (fun l => (l.n, l.code))])
    (refs :=
      [(8, 12), (9, 31), (13, 4), (0, 16), (21, 0), (11, 22), (10, 25), (2, 19), (3, 29), (4, 15),
       (17, 0), (15, 14), (12, 26), (14, 5), (16, 28), (1, 15), (19, 16), (12, 24), (6, 3),
       (7, 15), (18, 1), (5, 2), (20, 22), (1, 16)])
    (imports :=
      [(8, 0o442313440314143430134312110333434330114114310433433140343144330),
       (8, 0o134341410312332330311414130414132140334431130431344340342114330),
       (8, 0o144323410414413440331314130414334340113241110243134120443133440),
       (8, 0o343132330113134410414413140323113130144314210242343420134114410),
       (8, 0o114334410331414130434444340113131310433344140334143330244413320),
       (8, 0o323414330341134230144433410434141440314114330144344110334314430),
       (8, 0o311433430313144130444331140224443420341314230413434440144341110),
       (8, 0o143144310344123430431313440134414310144411310334234430133144310),
       (8, 0o341341430144333410413331440314434130143433110421334440143343210),
       (8, 0o113441410244134120411243440114344110333411130421324340144433210),
       (8, 0o123143310123344210312313230314413130143432110343434430134143410),
       (8, 0o411311340133144110213321320133433110431113340431433340134241310),
       (8, 0o112412410431341140134142310443441340143134410332413430141443310),
       (5, 0o114400010434000140430004340100044310),
       (8, 0o331444330431442340411141340143341110224441420344413230132434410),
       (8, 0o341312430341431430113231410331331130224143320342321230141334410),
       (8, 0o142124210414134440431312140434114340313211330444334140124113410),
       (8, 0o141433310142224410314141430414342140334324130413214340134434110),
       (8, 0o133141310412343340411343140343212130323431430311433230133423110),
       (8, 0o433341440331342330221133320413131240143431110331413430142313310),
       (7, 0o331414030121230310133401210343041330410123440304343130),
       (8, 0o113243410343413130413313440311323130132443110433131340143132310),
       (8, 0o413244440414332140113443110243424120414433440134343110142444310),
       (8, 0o132444410114344310234412120144444310133434410334444330244143320)])
    (CycleCode.dead_cons dead736 <|
      CycleCode.dead_cons dead768 <|
      CycleCode.dead_cons dead1096 <|
      CycleCode.dead_cons dead1113 <|
      CycleCode.dead_cons dead1137 <|
      CycleCode.dead_cons dead1214 <|
      CycleCode.dead_cons dead1362 <|
      CycleCode.dead_cons dead1433 <|
      CycleCode.dead_cons dead1469 <|
      CycleCode.dead_cons dead1474 <|
      CycleCode.dead_cons dead1479 <|
      CycleCode.dead_cons dead1500 <|
      CycleCode.dead_cons dead1591 <|
      CycleCode.dead_cons dead1865 <|
      CycleCode.dead_cons dead1891 <|
      CycleCode.dead_cons dead1946 <|
      CycleCode.dead_cons dead1985 <|
      CycleCode.dead_cons dead2058 <|
      CycleCode.dead_cons dead2116 <|
      CycleCode.dead_cons dead2123 <|
      CycleCode.dead_cons dead2149 <|
      CycleCode.dead_cons dead2151 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S4N0.RA1891
