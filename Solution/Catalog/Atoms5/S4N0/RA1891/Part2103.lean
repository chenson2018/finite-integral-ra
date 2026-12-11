/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S4N0.RA1891.Base
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part522
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part794
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part827
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part839
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1199
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1235
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1399
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1402
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1439
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1507
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1592
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1739
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1895
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1933
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1934
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1986
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1997
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2021
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2023
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2070
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2082
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2085
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2091
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2092
public import Solution.Theory.Chunks9

/-!
# The refutation of $1891_{3013}$, part 2103
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S4N0.RA1891

open Cslib.RelationAlgebra

/-- The lemmas of part 2103. -/
def lemmas2103 : List CycleCode.ChunkLemma :=
  [⟨8, 0o314343330134411110313444330114434110324443130313144230231444120, 0, 1, 2, 3,
    [0x00550841762, 0x10461082457, 0x21434587261, 0x31531824675, 0x40245327816, 0x51507843106,
    0x61447680251, 0x71570856124, 0x81242163875, 0x91116354287, 0xa0040156278], [0, 1, 2, 3, 4, 0,
    1, 5, 6, 7, 8, 9, 10]⟩,
   ⟨8, 0o423341140413321240114233110442333140124434410231222220211334320, 0, 1, 3, 3,
    [0xb1782431706, 0xc1101274683, 0xd0463582471, 0xe0436082471, 0xf1061405738, 0x100363428071,
    0x110784065723, 0x121407283164, 0x130225674830, 0x141075104638, 0x150360328471,
    0x161174216083, 0x171785406732], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]⟩,
   ⟨8, 0o413143440411343140434233140334411330431434340413424340143341110, 0, 1, 3, 3,
    [0x180204257861, 0x190106741582, 0x1a1275642810, 0x1b1628051473, 0x1c1165407281], [0, 1, 1, 2,
    3, 4]⟩]

/-- The networks of the lemmas of part 2103 are well formed and occur in no representation. -/
theorem dead2103 : ∀ p ∈ lemmas2103.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunkW _
    (auts := auts)
    (prev :=
      [lemmas522.map (fun l => (l.n, l.code)),
       lemmas794.map (fun l => (l.n, l.code)),
       lemmas827.map (fun l => (l.n, l.code)),
       lemmas839.map (fun l => (l.n, l.code)),
       lemmas1199.map (fun l => (l.n, l.code)),
       lemmas1235.map (fun l => (l.n, l.code)),
       lemmas1399.map (fun l => (l.n, l.code)),
       lemmas1402.map (fun l => (l.n, l.code)),
       lemmas1439.map (fun l => (l.n, l.code)),
       lemmas1507.map (fun l => (l.n, l.code)),
       lemmas1592.map (fun l => (l.n, l.code)),
       lemmas1739.map (fun l => (l.n, l.code)),
       lemmas1895.map (fun l => (l.n, l.code)),
       lemmas1933.map (fun l => (l.n, l.code)),
       lemmas1934.map (fun l => (l.n, l.code)),
       lemmas1986.map (fun l => (l.n, l.code)),
       lemmas1997.map (fun l => (l.n, l.code)),
       lemmas2021.map (fun l => (l.n, l.code)),
       lemmas2023.map (fun l => (l.n, l.code)),
       lemmas2070.map (fun l => (l.n, l.code)),
       lemmas2082.map (fun l => (l.n, l.code)),
       lemmas2085.map (fun l => (l.n, l.code)),
       lemmas2091.map (fun l => (l.n, l.code)),
       lemmas2092.map (fun l => (l.n, l.code))])
    (refs :=
      [(18, 17), (23, 26), (21, 2), (19, 14), (6, 14), (11, 22), (15, 26), (1, 3), (13, 19),
       (13, 18), (17, 23), (5, 16), (2, 7), (3, 19), (9, 22), (3, 21), (8, 21), (3, 23), (14, 5),
       (4, 19), (3, 25), (7, 19), (2, 14), (20, 27), (0, 30), (10, 21), (12, 23), (22, 15),
       (16, 10)])
    (imports :=
      [(8, 0o443411340242311420431113440443142340313131430341113130431113440),
       (8, 0o111431310233443120214431320144243110134344410341444330133324410),
       (8, 0o111443210433143140314131330114443110344414130343414430123344410),
       (8, 0o214134120443143140134234410133413310434314340414423340113344110),
       (8, 0o311444330131441110331241330413441340133441110344423330131443410),
       (7, 0o134444010324230330133404210233044320210423320104343110),
       (8, 0o341314330424314440213111220221434120132133210444111340334142430),
       (8, 0o411443340231213120314331330134441110134424310433134340133344310),
       (8, 0o134133410434334340124434310314114230141334110233344420144311310),
       (8, 0o123344410314344230114143110443134140133434410334413330144413310),
       (8, 0o443314440241132420413333440131431110433113340444331340242343420),
       (8, 0o114414210312344130324414130243442220122134410134443210124142310),
       (8, 0o241414320212242420334111130432442340113124310244412120432143440),
       (8, 0o342314230131432410241222320114331410442141140324324430122232210),
       (8, 0o341143230123142410333121230211313320442413140323411430122232210),
       (8, 0o211334220222124120414311240413432140212314120424233140124142210),
       (8, 0o313214230411432140413323140234221120343143330124334410122223210),
       (8, 0o231212120311344330131341110443321340241131420432433440114431310),
       (8, 0o144321410324134430212434220141234110243212420221341420144323210),
       (8, 0o434421340421213340412314240313141130243222120131133410433113340),
       (8, 0o211434220241312120222241420413441240132332110424123340122442210),
       (8, 0o133214210433312340134323310244223320113134410324134130122223210),
       (8, 0o431312440321413330244211220224231420124144210432124240443124340),
       (8, 0o214234220143213110414334440113423110344324130434133440123344310),
       (8, 0o413433140343114130441343440124243410143311210433134440414423340),
       (8, 0o344133130414413440331444130443314340234341420143143310113434410),
       (8, 0o134334310333124330141344310433333440131311310444233340134431410),
       (8, 0o413343340414333140413313140231434120344433330443331440133144410),
       (8, 0o314343330341322130344134430314131430314434130333214130432314340)])
    (CycleCode.dead_cons dead522 <|
      CycleCode.dead_cons dead794 <|
      CycleCode.dead_cons dead827 <|
      CycleCode.dead_cons dead839 <|
      CycleCode.dead_cons dead1199 <|
      CycleCode.dead_cons dead1235 <|
      CycleCode.dead_cons dead1399 <|
      CycleCode.dead_cons dead1402 <|
      CycleCode.dead_cons dead1439 <|
      CycleCode.dead_cons dead1507 <|
      CycleCode.dead_cons dead1592 <|
      CycleCode.dead_cons dead1739 <|
      CycleCode.dead_cons dead1895 <|
      CycleCode.dead_cons dead1933 <|
      CycleCode.dead_cons dead1934 <|
      CycleCode.dead_cons dead1986 <|
      CycleCode.dead_cons dead1997 <|
      CycleCode.dead_cons dead2021 <|
      CycleCode.dead_cons dead2023 <|
      CycleCode.dead_cons dead2070 <|
      CycleCode.dead_cons dead2082 <|
      CycleCode.dead_cons dead2085 <|
      CycleCode.dead_cons dead2091 <|
      CycleCode.dead_cons dead2092 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S4N0.RA1891
