/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S2N1.RA1173.Base
public import Solution.Catalog.Atoms5.S2N1.RA1173.Part1
public import Solution.Catalog.Atoms5.S2N1.RA1173.Part3
public import Solution.Catalog.Atoms5.S2N1.RA1173.Part4
public import Solution.Catalog.Atoms5.S2N1.RA1173.Part6
public import Solution.Catalog.Atoms5.S2N1.RA1173.Part11
public import Solution.Catalog.Atoms5.S2N1.RA1173.Part12
public import Solution.Catalog.Atoms5.S2N1.RA1173.Part15
public import Solution.Catalog.Atoms5.S2N1.RA1173.Part17
public import Solution.Catalog.Atoms5.S2N1.RA1173.Part20
public import Solution.Catalog.Atoms5.S2N1.RA1173.Part21
public import Solution.Catalog.Atoms5.S2N1.RA1173.Part24
public import Solution.Catalog.Atoms5.S2N1.RA1173.Part25
public import Solution.Catalog.Atoms5.S2N1.RA1173.Part26
public import Solution.Catalog.Atoms5.S2N1.RA1173.Part43
public import Solution.Catalog.Atoms5.S2N1.RA1173.Part46
public import Solution.Catalog.Atoms5.S2N1.RA1173.Part56
public import Solution.Catalog.Atoms5.S2N1.RA1173.Part57
public import Solution.Catalog.Atoms5.S2N1.RA1173.Part60
public import Solution.Catalog.Atoms5.S2N1.RA1173.Part64
public import Solution.Catalog.Atoms5.S2N1.RA1173.Part65
public import Solution.Catalog.Atoms5.S2N1.RA1173.Part69
public import Solution.Catalog.Atoms5.S2N1.RA1173.Part71
public import Solution.Catalog.Atoms5.S2N1.RA1173.Part72
public import Solution.Catalog.Atoms5.S2N1.RA1173.Part73
public import Solution.Catalog.Atoms5.S2N1.RA1173.Part74
public import Solution.Catalog.Atoms5.S2N1.RA1173.Part75
public import Solution.Catalog.Atoms5.S2N1.RA1173.Part76
public import Solution.Catalog.Atoms5.S2N1.RA1173.Part77
public import Solution.Catalog.Atoms5.S2N1.RA1173.Part78

/-!
# The refutation of $1173_{1316}$, part 80
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S2N1.RA1173

open Cslib.RelationAlgebra

/-- The lemmas of part 80. -/
def lemmas80 : List CycleCode.ChunkLemma :=
  [⟨6, 0o444310030134400310433003430320043440100134210, 0, 1, 4, 2, [0o00400361504,
    0o10200034615, 0o20300006453, 0o30100005063, 0o40200054631, 0o50200123604, 0o61200054631,
    0o70200034615, 0o100400064312, 0o110200005641], [0, 1, 2, 3, 4, 5, 5, 6, 7, 8, 9, 0, 1]⟩,
   ⟨6, 0o324340040333300240111003410430044130400341430, 0, 1, 2, 4, [0o120300326514,
    0o130100423561, 0o140100523461, 0o150300216543, 0o160000003146, 0o170300126534,
    0o200000432516, 0o211000014256, 0o220200052614, 0o230100041063, 0o241000134526,
    0o160300006452, 0o251400061345, 0o260400561023, 0o270400162045, 0o300500621543,
    0o30100003264], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 4, 16, 16, 11, 9, 9]⟩,
   ⟨6, 0o343410040143300310443004330120034310400144230, 0, 1, 2, 4, [0o160300006514,
    0o30300006321, 0o160300006325, 0o310200540613, 0o320200540613, 0o330200540613, 0o340200043610,
    0o250200035624, 0o350000013456, 0o111000034016, 0o211300026354, 0o360200140635,
    0o371200305614], [0, 1, 2, 3, 4, 5, 0, 6, 6, 7, 8, 0, 9, 9, 3, 10, 5, 11, 12, 0, 6, 6]⟩,
   ⟨5, 0o344100040231000320410003430400011130, 0, 1, 4, 4, [0o400300005314, 0o411400054310,
    0o411300045013, 0o251300005213, 0o220100034051, 0o160100003051, 0o421000420315,
    0o110200004513, 0o430300015342, 0o440500540312, 0o450100104352], [0, 1, 2, 3, 3, 4, 5, 5, 5,
    0, 1, 2, 6, 7, 5, 5, 5, 0, 1, 2, 8, 7, 9, 10, 4]⟩,
   ⟨5, 0o134400010144000410320003340300033240, 0, 1, 3, 3, [0o400200024513, 0o160300005241,
    0o460000130245, 0o110400054012, 0o470300405213, 0o501300405213, 0o510200402513,
    0o410400052413, 0o160000004315, 0o521100420351, 0o340400054012, 0o530500502413,
    0o540400450213], [0, 1, 2, 3, 1, 4, 5, 6, 7, 8, 9, 10, 11, 12]⟩,
   ⟨7, 0o214113020111110110223403120422011230220114220304132240, 0, 1, 3, 2, [0o551000064307,
    0o560103420675], [0, 1]⟩,
   ⟨7, 0o211431020111110110242201120243031320220412320401124230, 0, 1, 2, 4, [0o551000063217,
    0o570002341657], [0, 1]⟩,
   ⟨7, 0o241321020311310340241201120234041320220241420301123240, 0, 1, 3, 2, [0o601100236170,
    0o610000425167, 0o620000163407], [0, 1, 0, 2]⟩]

/-- The networks of the lemmas of part 80 are well formed and occur in no representation. -/
theorem dead80 : ∀ p ∈ lemmas80.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunk _
    (auts := auts)
    (prev :=
      [lemmas1.map (fun l => (l.n, l.code)),
       lemmas3.map (fun l => (l.n, l.code)),
       lemmas4.map (fun l => (l.n, l.code)),
       lemmas6.map (fun l => (l.n, l.code)),
       lemmas11.map (fun l => (l.n, l.code)),
       lemmas12.map (fun l => (l.n, l.code)),
       lemmas15.map (fun l => (l.n, l.code)),
       lemmas17.map (fun l => (l.n, l.code)),
       lemmas20.map (fun l => (l.n, l.code)),
       lemmas21.map (fun l => (l.n, l.code)),
       lemmas24.map (fun l => (l.n, l.code)),
       lemmas25.map (fun l => (l.n, l.code)),
       lemmas26.map (fun l => (l.n, l.code)),
       lemmas43.map (fun l => (l.n, l.code)),
       lemmas46.map (fun l => (l.n, l.code)),
       lemmas56.map (fun l => (l.n, l.code)),
       lemmas57.map (fun l => (l.n, l.code)),
       lemmas60.map (fun l => (l.n, l.code)),
       lemmas64.map (fun l => (l.n, l.code)),
       lemmas65.map (fun l => (l.n, l.code)),
       lemmas69.map (fun l => (l.n, l.code)),
       lemmas71.map (fun l => (l.n, l.code)),
       lemmas72.map (fun l => (l.n, l.code)),
       lemmas73.map (fun l => (l.n, l.code)),
       lemmas74.map (fun l => (l.n, l.code)),
       lemmas75.map (fun l => (l.n, l.code)),
       lemmas76.map (fun l => (l.n, l.code)),
       lemmas77.map (fun l => (l.n, l.code)),
       lemmas78.map (fun l => (l.n, l.code))])
    (refs :=
      [(26, 16), (20, 11), (17, 30), (28, 1), (10, 20), (23, 0), (19, 25), (20, 12), (12, 14),
       (24, 5), (16, 13), (14, 19), (14, 24), (13, 9), (8, 0), (23, 2), (26, 19), (26, 21),
       (9, 19), (26, 20), (18, 1), (27, 11), (21, 15), (14, 34), (13, 40), (3, 5), (3, 8), (7, 4),
       (15, 0), (17, 29), (23, 3), (11, 12), (4, 5), (4, 4), (25, 30), (28, 26), (28, 27),
       (6, 40), (22, 46), (26, 30), (9, 15), (9, 17), (5, 1), (21, 22), (28, 35), (2, 0), (28, 6),
       (28, 7), (0, 39), (28, 28), (1, 4)])
    (imports :=
      [(6, 0o133310010213200420413004130140044110300124340),
       (6, 0o434110030113300410243003120220014320400144230),
       (5, 0o431400030411000430310001140400031130), (4, 0o144000010440000330100003310),
       (6, 0o134410010414300430114003110320033140300143240),
       (6, 0o442130030312400340431002130310012440300431140),
       (6, 0o143310010313400340213004120420044130400134230),
       (6, 0o434110030143300410243003320220014320400144230),
       (6, 0o434120030432100430143003410340012340400214330),
       (5, 0o143100010443000330420004330400014230),
       (6, 0o132140010134400410141002410330013340400331430),
       (6, 0o334130040131400410231003420230011420400431430),
       (6, 0o423130030141400210431004330230011420400431430),
       (6, 0o413410030344100140224004320320033240300113240), (4, 0o143000010430000330400004430),
       (6, 0o334140040131400410131003410230011420400331430),
       (6, 0o334310040121400410341003240320041340300131240),
       (5, 0o343400040431000330410004430400031130), (5, 0o413300030144000110430004330400043430),
       (5, 0o334300040431000430210003420300041140),
       (6, 0o133440010321100440341004240310031340300311140),
       (5, 0o314100040133000110320003440300014240),
       (6, 0o334420040423100430431003230410034430100211110),
       (6, 0o334440040321100440343003240430031330400314430),
       (6, 0o342140040434100330441002430320013340300311240),
       (6, 0o311440040313100140234001120430034430300313440),
       (6, 0o313440040313100140234004120430034430300313440),
       (6, 0o314440040313100140234003120430034430300313440),
       (5, 0o143300010443000330420004330400044230), (5, 0o343300040131000310420004430400041230),
       (6, 0o443330030321400340241004220310041340300431140),
       (6, 0o443310030124300310334004240320043440300143240),
       (5, 0o413100030141000110340004340300011340), (5, 0o313400040431000130410004430300031140),
       (6, 0o314310040123400110143003210420044330400134230),
       (6, 0o341110040343300340213001320420014130400144230),
       (6, 0o134430010134400410131003410320033440300431240),
       (6, 0o434330030114100410334003140320043440300413240),
       (6, 0o334340040411300430233003120410041430400344130),
       (6, 0o443410030324300340133004210310033440300144140),
       (6, 0o344310040423400330441003230410044330400131130),
       (6, 0o434410030234300420431003430310033440300141140),
       (6, 0o431330030213400420443001130430044330400434430),
       (6, 0o434330030234300420431003430410043430300441140),
       (6, 0o443410030433300330243004420310034340300144140),
       (5, 0o134300010231000420230003420400041430),
       (7, 0o242341020241110320214102320431041130320313440301111240),
       (7, 0o232314020241110420211402320413041130230111120403134430),
       (6, 0o232320020141300410241002320240041320300241340),
       (6, 0o441310030124400310322001240220043220400132230),
       (6, 0o241320020141300310241001320240041320300241340)])
    (CycleCode.dead_cons dead1 <|
      CycleCode.dead_cons dead3 <|
      CycleCode.dead_cons dead4 <|
      CycleCode.dead_cons dead6 <|
      CycleCode.dead_cons dead11 <|
      CycleCode.dead_cons dead12 <|
      CycleCode.dead_cons dead15 <|
      CycleCode.dead_cons dead17 <|
      CycleCode.dead_cons dead20 <|
      CycleCode.dead_cons dead21 <|
      CycleCode.dead_cons dead24 <|
      CycleCode.dead_cons dead25 <|
      CycleCode.dead_cons dead26 <|
      CycleCode.dead_cons dead43 <|
      CycleCode.dead_cons dead46 <|
      CycleCode.dead_cons dead56 <|
      CycleCode.dead_cons dead57 <|
      CycleCode.dead_cons dead60 <|
      CycleCode.dead_cons dead64 <|
      CycleCode.dead_cons dead65 <|
      CycleCode.dead_cons dead69 <|
      CycleCode.dead_cons dead71 <|
      CycleCode.dead_cons dead72 <|
      CycleCode.dead_cons dead73 <|
      CycleCode.dead_cons dead74 <|
      CycleCode.dead_cons dead75 <|
      CycleCode.dead_cons dead76 <|
      CycleCode.dead_cons dead77 <|
      CycleCode.dead_cons dead78 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S2N1.RA1173
