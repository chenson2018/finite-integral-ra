/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S2N1.RA1173.Base
public import Solution.Catalog.Atoms5.S2N1.RA1173.Part0
public import Solution.Catalog.Atoms5.S2N1.RA1173.Part1
public import Solution.Catalog.Atoms5.S2N1.RA1173.Part2
public import Solution.Catalog.Atoms5.S2N1.RA1173.Part3
public import Solution.Catalog.Atoms5.S2N1.RA1173.Part4
public import Solution.Catalog.Atoms5.S2N1.RA1173.Part6
public import Solution.Catalog.Atoms5.S2N1.RA1173.Part7
public import Solution.Catalog.Atoms5.S2N1.RA1173.Part8
public import Solution.Catalog.Atoms5.S2N1.RA1173.Part9
public import Solution.Catalog.Atoms5.S2N1.RA1173.Part10
public import Solution.Catalog.Atoms5.S2N1.RA1173.Part11
public import Solution.Catalog.Atoms5.S2N1.RA1173.Part13
public import Solution.Catalog.Atoms5.S2N1.RA1173.Part17
public import Solution.Catalog.Atoms5.S2N1.RA1173.Part18
public import Solution.Catalog.Atoms5.S2N1.RA1173.Part20
public import Solution.Catalog.Atoms5.S2N1.RA1173.Part21
public import Solution.Catalog.Atoms5.S2N1.RA1173.Part25
public import Solution.Catalog.Atoms5.S2N1.RA1173.Part26
public import Solution.Catalog.Atoms5.S2N1.RA1173.Part27

/-!
# The refutation of $1173_{1316}$, part 30
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S2N1.RA1173

open Cslib.RelationAlgebra

/-- The lemmas of part 30. -/
def lemmas30 : List CycleCode.ChunkLemma :=
  [⟨6, 0o334120040344100440311003340310013140400211130, 0, 1, 1, 2, [0o01200513642,
    0o11200031625, 0o20200513624, 0o31200513642, 0o40400162340, 0o51400164320], [0, 1, 2, 3, 4, 4,
    4, 5, 5, 5]⟩,
   ⟨7, 0o123241010311440240242104120244021320230332320101313410, 0, 1, 2, 3, [0o60200460715,
    0o71500706451, 0o100500706451, 0o111400372154, 0o120000006517, 0o130500706451, 0o140500706451,
    0o11400073415, 0o70500756203, 0o120000005317, 0o151005046217, 0o160104561273], [0, 1, 2, 3, 4,
    3, 5, 6, 7, 7, 0, 1, 8, 9, 4, 9, 10, 11, 4, 9]⟩,
   ⟨7, 0o431144030311410440241201120244011320320331340103123210, 0, 1, 4, 2, [0o101200435706,
    0o111400372064, 0o141200435706, 0o11400073406, 0o70500750213, 0o120000006307, 0o171405672403,
    0o201303647205], [0, 1, 1, 2, 3, 3, 4, 5, 5, 6, 5, 7, 5]⟩,
   ⟨7, 0o431331030411330430231201120233041420420441430101424210, 0, 1, 3, 2, [0o71200436705,
    0o110400372054, 0o10400073405, 0o211200602713, 0o220200436750, 0o120100005370, 0o230205423760,
    0o241200206713, 0o250000534167], [0, 1, 1, 2, 3, 4, 5, 5, 5, 6, 7, 8, 5, 5, 5]⟩,
   ⟨7, 0o423142030411140230232404120233011420210312420102334110, 0, 1, 4, 2, [0o260002345107,
    0o271500753416, 0o301301547630, 0o120000005247, 0o311500753416, 0o320200534761, 0o11000053467,
    0o330403471205, 0o21100520374, 0o341500713465, 0o350102341570, 0o360003425107,
    0o371100506172], [0, 1, 2, 3, 3, 4, 5, 6, 7, 8, 9, 10, 1, 2, 11, 12, 4, 5, 6]⟩,
   ⟨7, 0o131133010323120440114301210214014120420413130404243230, 0, 1, 2, 2, [0o241200026745,
    0o400607630251], [0, 1]⟩,
   ⟨7, 0o112233010311430140113102110342021140120434310104412210, 0, 1, 3, 2, [0o411400671405,
    0o71500740316, 0o420200304751, 0o11200043715], [0, 1, 2, 2, 3, 0, 2]⟩]

/-- The networks of the lemmas of part 30 are well formed and occur in no representation. -/
theorem dead30 : ∀ p ∈ lemmas30.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunk _
    (auts := auts)
    (prev :=
      [lemmas0.map (fun l => (l.n, l.code)),
       lemmas1.map (fun l => (l.n, l.code)),
       lemmas2.map (fun l => (l.n, l.code)),
       lemmas3.map (fun l => (l.n, l.code)),
       lemmas4.map (fun l => (l.n, l.code)),
       lemmas6.map (fun l => (l.n, l.code)),
       lemmas7.map (fun l => (l.n, l.code)),
       lemmas8.map (fun l => (l.n, l.code)),
       lemmas9.map (fun l => (l.n, l.code)),
       lemmas10.map (fun l => (l.n, l.code)),
       lemmas11.map (fun l => (l.n, l.code)),
       lemmas13.map (fun l => (l.n, l.code)),
       lemmas17.map (fun l => (l.n, l.code)),
       lemmas18.map (fun l => (l.n, l.code)),
       lemmas20.map (fun l => (l.n, l.code)),
       lemmas21.map (fun l => (l.n, l.code)),
       lemmas25.map (fun l => (l.n, l.code)),
       lemmas26.map (fun l => (l.n, l.code)),
       lemmas27.map (fun l => (l.n, l.code))])
    (refs :=
      [(18, 12), (4, 0), (11, 29), (6, 33), (7, 8), (7, 9), (2, 42), (0, 20), (3, 1), (5, 41),
       (14, 0), (2, 1), (3, 2), (8, 31), (18, 18), (18, 16), (16, 20), (5, 31), (3, 4), (18, 20),
       (1, 39), (12, 24), (9, 33), (10, 32), (16, 42), (10, 33), (11, 28), (4, 7), (13, 2),
       (17, 46), (17, 45), (15, 2), (18, 25), (18, 28), (2, 13)])
    (imports :=
      [(6, 0o141430010124300310334001240320033440300443240),
       (5, 0o134300010231000420230003420400041430),
       (6, 0o131430010124300410334001240320033440300443240),
       (6, 0o143430010124300310434004230240033420300443340),
       (6, 0o241340020344100340431001330410043430100311110),
       (6, 0o241330020344100340431001330410043430100411110),
       (6, 0o211240020114100110213001120320023140300314240),
       (6, 0o231240020114100410213001120320023140300314240),
       (6, 0o231230020113100410214001120420024130400413230),
       (6, 0o123120010143100210214004320420014130400213230), (4, 0o143000010430000330400004430),
       (6, 0o214230020113100110214003120420024130400413230),
       (6, 0o234230020113100410214003120420024130400413230),
       (7, 0o341131040113120310232101120234014420220412420301213240),
       (7, 0o422412030141110210424302330243031220220113320402144230),
       (7, 0o411411030114310110214301120422033130220143220401142230),
       (7, 0o124231010411330230132303110243021420210442320101444110),
       (6, 0o141410010241300320132001310240031420300142340),
       (6, 0o241320020141300310241001320240041320300241340),
       (7, 0o411133030321420140224201220413011230140433110104224310),
       (6, 0o232320020141300410241002320240041320300241340),
       (6, 0o143310010231400320141004410420041330400131230),
       (7, 0o241213020213310320324301140143024210120143310404144230),
       (6, 0o413210030131400110243004420220021320400134230),
       (7, 0o122431010334130240422302430214033220420412130401443230),
       (6, 0o414210030131400110243003420220021320400134230),
       (6, 0o144310010214300320422003130220043220400142230),
       (7, 0o243231020323430340243104220211024320110434110301411140),
       (6, 0o243140020324100340231004220240013420300311340),
       (7, 0o242141020231130320233402420121011410340314240301431340),
       (7, 0o221331020332440240121401410143042210120431310401334230),
       (6, 0o341410040213100320341001140220034320400111230),
       (7, 0o312432040131130110422102430223031220440412230102414310),
       (6, 0o141410010223200320314001240130034110300123440),
       (6, 0o211140020134100110443001430420013330400314230)])
    (CycleCode.dead_cons dead0 <|
      CycleCode.dead_cons dead1 <|
      CycleCode.dead_cons dead2 <|
      CycleCode.dead_cons dead3 <|
      CycleCode.dead_cons dead4 <|
      CycleCode.dead_cons dead6 <|
      CycleCode.dead_cons dead7 <|
      CycleCode.dead_cons dead8 <|
      CycleCode.dead_cons dead9 <|
      CycleCode.dead_cons dead10 <|
      CycleCode.dead_cons dead11 <|
      CycleCode.dead_cons dead13 <|
      CycleCode.dead_cons dead17 <|
      CycleCode.dead_cons dead18 <|
      CycleCode.dead_cons dead20 <|
      CycleCode.dead_cons dead21 <|
      CycleCode.dead_cons dead25 <|
      CycleCode.dead_cons dead26 <|
      CycleCode.dead_cons dead27 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S2N1.RA1173
