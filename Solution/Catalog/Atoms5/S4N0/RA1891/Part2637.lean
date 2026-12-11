/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S4N0.RA1891.Base
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part997
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1720
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1750
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1891
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1964
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2432
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2498
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2503
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2538
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2613
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2622
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2626
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2629
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2631
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2633
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2634
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2635
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2636
public import Solution.Theory.Chunks9

/-!
# The refutation of $1891_{3013}$, part 2637
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S4N0.RA1891

open Cslib.RelationAlgebra

/-- The lemmas of part 2637. -/
def lemmas2637 : List CycleCode.ChunkLemma :=
  [⟨7, 0o344113030314140430331404130443014340330111430403443340, 0, 1, 2, 1, [0x00041623507,
    0x10041325607, 0x21051624307, 0x30200026753, 0x40002651347, 0x51052634107, 0x60052146307,
    0x70014532607], [0, 1, 2, 3, 4, 5, 6, 7]⟩,
   ⟨8, 0o441343340111313410333441130413331340144433110313143430233434120, 0, 1, 4, 2,
    [0x80201527846, 0x90060524178, 0xa0117206485, 0xb1471286504, 0xc1400085374, 0xd0275614820],
    [0, 1, 2, 3, 4, 5, 2]⟩,
   ⟨8, 0o433113440341342330422133440241411220442132440323411430142342210, 0, 1, 3, 3,
    [0xe0143516287, 0xf1356418723, 0x100658726041, 0x110305268714, 0x121567825104, 0x131648605137,
    0x140561840573, 0x150073641058, 0x160648351702, 0x170121056784, 0x181004176258], [0, 1, 2, 3,
    4, 5, 6, 7, 2, 8, 9, 10]⟩]

/-- The networks of the lemmas of part 2637 are well formed and occur in no representation. -/
theorem dead2637 : ∀ p ∈ lemmas2637.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunkW _
    (auts := auts)
    (prev :=
      [lemmas997.map (fun l => (l.n, l.code)),
       lemmas1720.map (fun l => (l.n, l.code)),
       lemmas1750.map (fun l => (l.n, l.code)),
       lemmas1891.map (fun l => (l.n, l.code)),
       lemmas1964.map (fun l => (l.n, l.code)),
       lemmas2432.map (fun l => (l.n, l.code)),
       lemmas2498.map (fun l => (l.n, l.code)),
       lemmas2503.map (fun l => (l.n, l.code)),
       lemmas2538.map (fun l => (l.n, l.code)),
       lemmas2613.map (fun l => (l.n, l.code)),
       lemmas2622.map (fun l => (l.n, l.code)),
       lemmas2626.map (fun l => (l.n, l.code)),
       lemmas2629.map (fun l => (l.n, l.code)),
       lemmas2631.map (fun l => (l.n, l.code)),
       lemmas2633.map (fun l => (l.n, l.code)),
       lemmas2634.map (fun l => (l.n, l.code)),
       lemmas2635.map (fun l => (l.n, l.code)),
       lemmas2636.map (fun l => (l.n, l.code))])
    (refs :=
      [(16, 7), (17, 0), (14, 17), (6, 0), (14, 5), (13, 7), (5, 24), (11, 25), (10, 20), (2, 10),
       (16, 2), (17, 1), (3, 5), (15, 1), (12, 9), (17, 3), (7, 19), (7, 8), (4, 20), (0, 26),
       (0, 27), (1, 14), (0, 29), (8, 25), (9, 1)])
    (imports :=
      [(8, 0o143334210134141410143323310443134440131313410424433340221211220),
       (8, 0o133344410431141340414313340413131140344414130334433430241114320),
       (8, 0o143413210141331410133423410434141340432133340423344340221212220),
       (5, 0o114400010334000130430004340100044310),
       (8, 0o334434230143432310314424430113243110411344140314343130222221120),
       (8, 0o341413230134442410331421330434244340132141310313444330222222120),
       (8, 0o413314440331433130114413310434431140433144340314344330243143120),
       (8, 0o114314110333444130143444310443333440133143410334443330214433320),
       (8, 0o241343320433231440341311330421333440114421210333331130131134310),
       (8, 0o313114330413234140334423130134213310313124330324344130134223210),
       (8, 0o332132430434134340131332310334414330141311310132334410144341310),
       (8, 0o431334140421324340444111240313431430141334110344213430414141440),
       (5, 0o114400010434000140430004340100044310),
       (8, 0o443114340143234410114333410323213130313124230344333130134323410),
       (8, 0o241441320241411420132131410433341340334442330111113310431334140),
       (8, 0o431342240334341330114321310444334140311434430112434110321231130),
       (8, 0o132334110413333340144332110324333430244334220414334440113334110),
       (8, 0o322341430234314220311342330344434130433431440331134330144443310),
       (8, 0o344432330314434430114434110242344120143344410112342410334333130),
       (8, 0o133312410141443310243133420412331440124143110342412230143334410),
       (8, 0o434234140311134330131434110443221340342311430324343430114322210),
       (8, 0o143343410124223410442313240144334410113422410333234130143133310),
       (8, 0o124134410113432210241244120133213410313341330414323140242423120),
       (8, 0o322312430114331210324342130334434230434134340432334340141444310),
       (8, 0o313224430143333110434143440314323330444234140224314420143434210)])
    (CycleCode.dead_cons dead997 <|
      CycleCode.dead_cons dead1720 <|
      CycleCode.dead_cons dead1750 <|
      CycleCode.dead_cons dead1891 <|
      CycleCode.dead_cons dead1964 <|
      CycleCode.dead_cons dead2432 <|
      CycleCode.dead_cons dead2498 <|
      CycleCode.dead_cons dead2503 <|
      CycleCode.dead_cons dead2538 <|
      CycleCode.dead_cons dead2613 <|
      CycleCode.dead_cons dead2622 <|
      CycleCode.dead_cons dead2626 <|
      CycleCode.dead_cons dead2629 <|
      CycleCode.dead_cons dead2631 <|
      CycleCode.dead_cons dead2633 <|
      CycleCode.dead_cons dead2634 <|
      CycleCode.dead_cons dead2635 <|
      CycleCode.dead_cons dead2636 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S4N0.RA1891
