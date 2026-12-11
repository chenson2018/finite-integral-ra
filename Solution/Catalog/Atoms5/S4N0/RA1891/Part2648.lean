/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S4N0.RA1891.Base
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2498
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2503
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2542
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2613
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2622
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2630
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2631
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2633
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2637
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2638
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2640
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2642
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2643
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2644
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2646
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2647
public import Solution.Theory.Chunks9

/-!
# The refutation of $1891_{3013}$, part 2648
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S4N0.RA1891

open Cslib.RelationAlgebra

/-- The lemmas of part 2648. -/
def lemmas2648 : List CycleCode.ChunkLemma :=
  [⟨8, 0o144331110413434440343134130312233430113343110321312130314323230, 0, 1, 4, 1,
    [0x01786253407, 0x10371358602, 0x20567815302, 0x31407683512, 0x40203521867, 0x50783456270,
    0x60475684123, 0x70523801576, 0x81406283745, 0x90300068532], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9,
    7]⟩,
   ⟨8, 0o433444140342334330414443440431342140321434330214341220314431130, 0, 1, 1, 3,
    [0xa1550824673, 0xb1648605237, 0xc1342078653, 0xd0040631728, 0xe1678340621, 0x90100035784,
    0xf1175342186, 0x101204376821, 0x110247360812, 0x121570865421, 0x131668405712,
    0x141300008741], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 8, 10, 8, 11, 11, 11, 11]⟩]

/-- The networks of the lemmas of part 2648 are well formed and occur in no representation. -/
theorem dead2648 : ∀ p ∈ lemmas2648.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunkW _
    (auts := auts)
    (prev :=
      [lemmas2498.map (fun l => (l.n, l.code)),
       lemmas2503.map (fun l => (l.n, l.code)),
       lemmas2542.map (fun l => (l.n, l.code)),
       lemmas2613.map (fun l => (l.n, l.code)),
       lemmas2622.map (fun l => (l.n, l.code)),
       lemmas2630.map (fun l => (l.n, l.code)),
       lemmas2631.map (fun l => (l.n, l.code)),
       lemmas2633.map (fun l => (l.n, l.code)),
       lemmas2637.map (fun l => (l.n, l.code)),
       lemmas2638.map (fun l => (l.n, l.code)),
       lemmas2640.map (fun l => (l.n, l.code)),
       lemmas2642.map (fun l => (l.n, l.code)),
       lemmas2643.map (fun l => (l.n, l.code)),
       lemmas2644.map (fun l => (l.n, l.code)),
       lemmas2646.map (fun l => (l.n, l.code)),
       lemmas2647.map (fun l => (l.n, l.code))])
    (refs :=
      [(11, 2), (15, 0), (15, 2), (7, 14), (1, 3), (9, 4), (6, 16), (4, 24), (8, 0), (3, 4),
       (12, 3), (12, 4), (10, 10), (14, 2), (7, 22), (2, 7), (5, 10), (5, 11), (13, 4), (15, 3),
       (0, 0)])
    (imports :=
      [(8, 0o114423310334131130411244340344344130444211440233324420131434310),
       (8, 0o134211310111333310433314140443321340141133410441333440233131420),
       (8, 0o123434410214313220143413110113344410433333140314143330243133120),
       (8, 0o133444210144314310143433410341144430311433430144141110424311440),
       (8, 0o332344130411433340313442130314331130131443110334344330113431310),
       (8, 0o443123440343133430311423430434313140414211340323344130143234210),
       (8, 0o414413340433134140113434310214343120213113120313344130134333110),
       (8, 0o142333410431433440413332340331431130113343310443331140143343410),
       (7, 0o344113030314140430331404130443014340330111430403443340),
       (5, 0o143400010344000430430003440100044310),
       (8, 0o313344130114311110211323120443434140343431430324133430311243230),
       (8, 0o134343410211223320344234130311131430314424130433221140343314330),
       (8, 0o444133340132434410113314310334312130132343310423334340134132210),
       (8, 0o344133130413111440234314120243313320423314440443133240211133420),
       (8, 0o334133330411224340312424130434111140314322330443244140234214420),
       (8, 0o434333340133314310342424330414333440224332120443144240134234410),
       (8, 0o411311440343441130324421430333333230144144310241443420241234420),
       (8, 0o344311330441444440212234420413331140131142110331423330234331320),
       (8, 0o133443310133414310211443320434443140333441330413144340234443120),
       (8, 0o233434420114344310434143140314144330433334140334414330244413320),
       (5, 0o114400010334000130430004340100044310)])
    (CycleCode.dead_cons dead2498 <|
      CycleCode.dead_cons dead2503 <|
      CycleCode.dead_cons dead2542 <|
      CycleCode.dead_cons dead2613 <|
      CycleCode.dead_cons dead2622 <|
      CycleCode.dead_cons dead2630 <|
      CycleCode.dead_cons dead2631 <|
      CycleCode.dead_cons dead2633 <|
      CycleCode.dead_cons dead2637 <|
      CycleCode.dead_cons dead2638 <|
      CycleCode.dead_cons dead2640 <|
      CycleCode.dead_cons dead2642 <|
      CycleCode.dead_cons dead2643 <|
      CycleCode.dead_cons dead2644 <|
      CycleCode.dead_cons dead2646 <|
      CycleCode.dead_cons dead2647 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S4N0.RA1891
