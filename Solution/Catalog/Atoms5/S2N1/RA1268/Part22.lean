/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S2N1.RA1268.Base
public import Solution.Catalog.Atoms5.S2N1.RA1268.Part4
public import Solution.Catalog.Atoms5.S2N1.RA1268.Part8
public import Solution.Catalog.Atoms5.S2N1.RA1268.Part12
public import Solution.Catalog.Atoms5.S2N1.RA1268.Part13
public import Solution.Catalog.Atoms5.S2N1.RA1268.Part14
public import Solution.Catalog.Atoms5.S2N1.RA1268.Part15
public import Solution.Catalog.Atoms5.S2N1.RA1268.Part16
public import Solution.Catalog.Atoms5.S2N1.RA1268.Part17
public import Solution.Catalog.Atoms5.S2N1.RA1268.Part18
public import Solution.Catalog.Atoms5.S2N1.RA1268.Part20
public import Solution.Catalog.Atoms5.S2N1.RA1268.Part21

/-!
# The refutation of $1268_{1316}$, part 22
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S2N1.RA1268

open Cslib.RelationAlgebra

/-- The lemmas of part 22. -/
def lemmas22 : List CycleCode.ChunkLemma :=
  [⟨6, 0o232440020222300420321002240320032240300341240, 0, 1, 2, 2, [0o00300006542,
    0o10100214065, 0o20100124065, 0o30100041360, 0o40505614320, 0o50505613420], [0, 1, 2, 3, 3, 4,
    5]⟩,
   ⟨6, 0o422240030224300220223002220310023240200344120, 0, 1, 2, 2, [0o60505621340,
    0o00300006531, 0o10100143065], [0, 1, 2]⟩,
   ⟨6, 0o232230020223300420213002220320024140300444240, 0, 1, 2, 2, [0o00300006542,
    0o70500634215], [0, 1]⟩,
   ⟨6, 0o322240040314200240243002120230023320200324420, 0, 1, 2, 2, [0o100300006541,
    0o30400061204, 0o00300006521, 0o110305426130, 0o120205412630, 0o130500651204, 0o140500613250],
    [0, 1, 1, 2, 3, 0, 1, 4, 5, 6, 0, 5]⟩,
   ⟨6, 0o224440020232300220221003420210032220300341140, 0, 1, 2, 2, [0o30100041360,
    0o150000421306, 0o10000421536, 0o160405261340, 0o170004213056, 0o200104210365], [0, 0, 1, 1,
    2, 0, 0, 0, 3, 4, 5]⟩,
   ⟨6, 0o234410020223400420232003220230034420200132420, 0, 1, 2, 2, [0o100300006251,
    0o210200240651, 0o220606304215, 0o230200310654], [0, 1, 2, 0, 3]⟩,
   ⟨6, 0o123440010324400240223004220230033220200334420, 0, 1, 2, 2, [0o100300006150,
    0o100300006140, 0o230300206153, 0o240606532104, 0o230300306142, 0o240606423105], [0, 1, 0, 2,
    2, 3, 1, 1, 4, 4, 0, 5, 0]⟩,
   ⟨6, 0o124440010343400240232003320320034440200332220, 0, 1, 2, 2, [0o00300006320,
    0o100300006150, 0o100300006240, 0o30200020635, 0o250200020634, 0o260401462053, 0o20400263105,
    0o270500623051], [0, 0, 1, 0, 1, 2, 2, 1, 3, 4, 4, 3, 5, 2, 2, 2, 6, 7, 1, 7, 1, 6, 7, 1]⟩]

/-- The networks of the lemmas of part 22 are well formed and occur in no representation. -/
theorem dead22 : ∀ p ∈ lemmas22.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunk _
    (auts := auts)
    (prev :=
      [lemmas4.map (fun l => (l.n, l.code)),
       lemmas8.map (fun l => (l.n, l.code)),
       lemmas12.map (fun l => (l.n, l.code)),
       lemmas13.map (fun l => (l.n, l.code)),
       lemmas14.map (fun l => (l.n, l.code)),
       lemmas15.map (fun l => (l.n, l.code)),
       lemmas16.map (fun l => (l.n, l.code)),
       lemmas17.map (fun l => (l.n, l.code)),
       lemmas18.map (fun l => (l.n, l.code)),
       lemmas20.map (fun l => (l.n, l.code)),
       lemmas21.map (fun l => (l.n, l.code))])
    (refs :=
      [(8, 0), (9, 2), (4, 3), (1, 2), (10, 1), (10, 0), (10, 2), (10, 11), (2, 0), (3, 29),
       (10, 28), (9, 1), (9, 3), (0, 6), (10, 30), (5, 36), (3, 32), (0, 4), (10, 39), (9, 0),
       (10, 40), (7, 2), (10, 46), (6, 5)])
    (imports :=
      [(4, 0o222000020220000220200002220), (6, 0o322220040232300220322002440230022220400242430),
       (6, 0o423230030222200220322004240230022220300422440),
       (5, 0o222300020223000220310002240200044120),
       (7, 0o242324020223320320224302220223044220310243240203244120),
       (7, 0o343224040232320320224304420231022220230243420203241420),
       (7, 0o322244040123120210322102240232024220230312420303212440),
       (7, 0o244244020322230340221403220232022220320321440203432220),
       (4, 0o232000020320000440400002230),
       (7, 0o323224040134320210222304420232023220320242440303242240),
       (7, 0o322324040413320230223202120423044230120244210303224240),
       (6, 0o423230030224300220223004220310023240200444120),
       (6, 0o223220020322200240223004220230022220400224430),
       (6, 0o322340040221300220232002220130041410200342420),
       (7, 0o414224030422410130243203220223022320210234220303124140),
       (7, 0o322324040221340220233202220123041410320244240203324220),
       (7, 0o323242040212430220322304140123022210320332240402444230),
       (6, 0o232320020442300430212002320120042110400242230),
       (7, 0o322224040222340220342102240232022320230242420303312440),
       (6, 0o322420040223400220213002220320034140200234220),
       (7, 0o232224020234410420223402420232023220230234420303132440),
       (5, 0o222300020223000220310002240400044130),
       (7, 0o424234030244130220224303320232023220320413440203442220),
       (6, 0o322420040223300220223002220320034240400244230)])
    (CycleCode.dead_cons dead4 <|
      CycleCode.dead_cons dead8 <|
      CycleCode.dead_cons dead12 <|
      CycleCode.dead_cons dead13 <|
      CycleCode.dead_cons dead14 <|
      CycleCode.dead_cons dead15 <|
      CycleCode.dead_cons dead16 <|
      CycleCode.dead_cons dead17 <|
      CycleCode.dead_cons dead18 <|
      CycleCode.dead_cons dead20 <|
      CycleCode.dead_cons dead21 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S2N1.RA1268
