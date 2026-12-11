/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S4N0.RA1891.Base
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part25
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part658
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1433
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1623
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2190
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2288
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2498
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2557
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2559
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2560
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2576
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2578
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2592
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2593
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2602
public import Solution.Theory.Chunks9

/-!
# The refutation of $1891_{3013}$, part 2603
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S4N0.RA1891

open Cslib.RelationAlgebra

/-- The lemmas of part 2603. -/
def lemmas2603 : List CycleCode.ChunkLemma :=
  [⟨7, 0o331144030134440310424301340413014240230444120304433330, 0, 1, 4, 3, [0x00562753410,
    0x11110624375, 0x21162341570, 0x30200045731, 0x41300047531, 0x51774560213], [0, 1, 2, 3, 4,
    5]⟩,
   ⟨8, 0o214343120313434130221444120334433230144441310313344430314444130, 0, 1, 3, 4,
    [0x60301428635, 0x71628365407, 0x41200043807, 0x81337468102, 0x90171026384, 0xa1265341802,
    0x41300068420, 0x30200064820, 0xb1571803264], [0, 0, 1, 2, 3, 2, 4, 5, 4, 6, 7, 8, 7, 7]⟩,
   ⟨8, 0o142334410234334420143312310324434430131333210444334340344141430, 0, 1, 3, 4,
    [0xc0530874216, 0x41200072805, 0x30200067830, 0x41300068730, 0xb1551802367, 0xd1786147203,
    0xe0324768310, 0x90151036287], [0, 1, 2, 3, 4, 2, 2, 5, 6, 6, 7]⟩,
   ⟨7, 0o114433010411240140314304130334041130440324340103434410, 0, 1, 2, 3, [0xf1607031524,
    0x101503754162, 0x111131520674, 0x121776031254], [0, 1, 2, 3]⟩]

/-- The networks of the lemmas of part 2603 are well formed and occur in no representation. -/
theorem dead2603 : ∀ p ∈ lemmas2603.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunkW _
    (auts := auts)
    (prev :=
      [lemmas25.map (fun l => (l.n, l.code)),
       lemmas658.map (fun l => (l.n, l.code)),
       lemmas1433.map (fun l => (l.n, l.code)),
       lemmas1623.map (fun l => (l.n, l.code)),
       lemmas2190.map (fun l => (l.n, l.code)),
       lemmas2288.map (fun l => (l.n, l.code)),
       lemmas2498.map (fun l => (l.n, l.code)),
       lemmas2557.map (fun l => (l.n, l.code)),
       lemmas2559.map (fun l => (l.n, l.code)),
       lemmas2560.map (fun l => (l.n, l.code)),
       lemmas2576.map (fun l => (l.n, l.code)),
       lemmas2578.map (fun l => (l.n, l.code)),
       lemmas2592.map (fun l => (l.n, l.code)),
       lemmas2593.map (fun l => (l.n, l.code)),
       lemmas2602.map (fun l => (l.n, l.code))])
    (refs :=
      [(14, 1), (7, 29), (2, 11), (6, 0), (10, 6), (13, 1), (11, 7), (1, 29), (4, 24), (5, 18),
       (12, 5), (14, 2), (0, 28), (8, 5), (9, 22), (3, 24), (13, 8), (13, 7), (14, 0)])
    (imports :=
      [(8, 0o133134410144223310114343410314414130413324140434234140343443330),
       (8, 0o432314340344433330141442410231334420331141330444341340133431410),
       (8, 0o114341310322344130314444230314432130344434130131444410334444330),
       (5, 0o114400010334000130430004340100044310), (5, 0o413300040134000110430003340100034310),
       (8, 0o441344340144233410433341440313134330444423140234333420133414310),
       (8, 0o341344430434344440311321330141134110433431440334431330244213320),
       (8, 0o413141340141144110424343440413211240231414120331433330134421310),
       (8, 0o444133140321413430113344210343311130344343430443133440113434410),
       (8, 0o314234430333444130144344310413323440341344130334433430144431310),
       (8, 0o441433340223431420434311240313443330344344130443333440131144410),
       (8, 0o441432340343443430413441440313343130144343110342443430133434410),
       (8, 0o133313410344434330111433410234134120243141320433344440344313330),
       (8, 0o331144130441433340333441430223411320434443240314343330113444110),
       (8, 0o233314420233344320113443310443433140143133410314443430344443130),
       (7, 0o214231020313340130414404140233023120130334310101443310),
       (8, 0o323414330314434230114233110321144130311144230434321140334311330),
       (8, 0o414333440231443120131234310333131330424341340213423220143314110),
       (8, 0o223431420434311240313343330441444140323333430111131210341443130)])
    (CycleCode.dead_cons dead25 <|
      CycleCode.dead_cons dead658 <|
      CycleCode.dead_cons dead1433 <|
      CycleCode.dead_cons dead1623 <|
      CycleCode.dead_cons dead2190 <|
      CycleCode.dead_cons dead2288 <|
      CycleCode.dead_cons dead2498 <|
      CycleCode.dead_cons dead2557 <|
      CycleCode.dead_cons dead2559 <|
      CycleCode.dead_cons dead2560 <|
      CycleCode.dead_cons dead2576 <|
      CycleCode.dead_cons dead2578 <|
      CycleCode.dead_cons dead2592 <|
      CycleCode.dead_cons dead2593 <|
      CycleCode.dead_cons dead2602 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S4N0.RA1891
