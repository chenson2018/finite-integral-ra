/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S4N0.RA1891.Base
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part621
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part789
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1538
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1739
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2198
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2199
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2232
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2498
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2559
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2560
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2577
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2582
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2590
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2593
public import Solution.Theory.Chunks9

/-!
# The refutation of $1891_{3013}$, part 2594
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S4N0.RA1891

open Cslib.RelationAlgebra

/-- The lemmas of part 2594. -/
def lemmas2594 : List CycleCode.ChunkLemma :=
  [⟨8, 0o233432120211232320144133110343441430123324410332313230112343310, 0, 1, 4, 4,
    [0x01204715832, 0x10658321074, 0x20404283651, 0x30200054832, 0x40146510782, 0x51046507128,
    0x60003645728, 0x70000740538, 0x80357418032, 0x90200263815], [0, 1, 0, 1, 2, 2, 3, 3, 4, 5, 6,
    7, 8, 8, 9]⟩,
   ⟨8, 0o444114340231134420213344320431411140423113340434331240334443330, 0, 1, 4, 4,
    [0xa0365418207, 0xb1781054672, 0xc0668032741, 0xd0416485072, 0xe0014670528, 0xf0454081672,
    0x100423687041, 0x110237260814], [0, 1, 0, 2, 3, 4, 5, 6, 7]⟩]

/-- The networks of the lemmas of part 2594 are well formed and occur in no representation. -/
theorem dead2594 : ∀ p ∈ lemmas2594.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunkW _
    (auts := auts)
    (prev :=
      [lemmas621.map (fun l => (l.n, l.code)),
       lemmas789.map (fun l => (l.n, l.code)),
       lemmas1538.map (fun l => (l.n, l.code)),
       lemmas1739.map (fun l => (l.n, l.code)),
       lemmas2198.map (fun l => (l.n, l.code)),
       lemmas2199.map (fun l => (l.n, l.code)),
       lemmas2232.map (fun l => (l.n, l.code)),
       lemmas2498.map (fun l => (l.n, l.code)),
       lemmas2559.map (fun l => (l.n, l.code)),
       lemmas2560.map (fun l => (l.n, l.code)),
       lemmas2577.map (fun l => (l.n, l.code)),
       lemmas2582.map (fun l => (l.n, l.code)),
       lemmas2590.map (fun l => (l.n, l.code)),
       lemmas2593.map (fun l => (l.n, l.code))])
    (refs :=
      [(13, 0), (10, 3), (0, 17), (7, 0), (1, 21), (1, 22), (2, 25), (11, 10), (6, 7), (3, 6),
       (9, 22), (8, 5), (13, 3), (4, 1), (12, 9), (5, 19), (11, 12), (11, 13)])
    (imports :=
      [(8, 0o311434430441443140241341420132441410133341310314432330143443110),
       (8, 0o144133110414423440123434110333414230123343310143243210313343430),
       (8, 0o434323140433113340112434310413433140142212110233143420113342310),
       (5, 0o114400010334000130430004340100044310),
       (8, 0o113433410232212120133343310124342310143323210133134410342433330),
       (8, 0o113443410222421120441343240114342410242441120433234440441432340),
       (8, 0o324313430134411210122244310134334210341142330313124430441431140),
       (6, 0o313440030413300140334003130410043340100434110),
       (8, 0o311134430321143130334341230412311340444314140334432430143434310),
       (6, 0o214340020113200110424004140430033240100424310),
       (8, 0o233314420233344320113443310443433140143133410314443430344443130),
       (8, 0o331144130441433340333441430223411320434443240314343330113444110),
       (8, 0o141143310443114440333431430414213340134413110443144340134324410),
       (8, 0o314334430312441130124434110143332210443344440334443430141333310),
       (8, 0o134334410344231330442134440341134430434322440314311330341314130),
       (8, 0o241324320411343440434331140433331340344234330414433440133334110),
       (8, 0o413133440141342110144333410142411410344334430433432440142344310),
       (8, 0o141342410143144410133431410433333340434413340422443340144334210)])
    (CycleCode.dead_cons dead621 <|
      CycleCode.dead_cons dead789 <|
      CycleCode.dead_cons dead1538 <|
      CycleCode.dead_cons dead1739 <|
      CycleCode.dead_cons dead2198 <|
      CycleCode.dead_cons dead2199 <|
      CycleCode.dead_cons dead2232 <|
      CycleCode.dead_cons dead2498 <|
      CycleCode.dead_cons dead2559 <|
      CycleCode.dead_cons dead2560 <|
      CycleCode.dead_cons dead2577 <|
      CycleCode.dead_cons dead2582 <|
      CycleCode.dead_cons dead2590 <|
      CycleCode.dead_cons dead2593 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S4N0.RA1891
