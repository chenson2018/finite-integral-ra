/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S2N1.RA1268.Base
public import Solution.Catalog.Atoms5.S2N1.RA1268.Part7
public import Solution.Catalog.Atoms5.S2N1.RA1268.Part15
public import Solution.Catalog.Atoms5.S2N1.RA1268.Part18
public import Solution.Catalog.Atoms5.S2N1.RA1268.Part20
public import Solution.Catalog.Atoms5.S2N1.RA1268.Part21
public import Solution.Catalog.Atoms5.S2N1.RA1268.Part23

/-!
# The refutation of $1268_{1316}$, part 24
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S2N1.RA1268

open Cslib.RelationAlgebra

/-- The lemmas of part 24. -/
def lemmas24 : List CycleCode.ChunkLemma :=
  [⟨6, 0o224420020323200240213003220320034140200224220, 0, 1, 2, 2, [0o00300006420,
    0o10304206153, 0o20501643025, 0o30606103425, 0o40501603452], [0, 0, 1, 2, 3, 4]⟩,
   ⟨6, 0o412430030242200120322002340220032220400422230, 0, 1, 2, 3, [0o00300006430,
    0o50404563012, 0o60300046315, 0o70205432610, 0o100004350216, 0o110205324610], [0, 1, 2, 3, 4,
    5]⟩,
   ⟨6, 0o222440020432100230223002420320032240300314240, 0, 1, 2, 2, [0o00300006532,
    0o120100213065, 0o130303216045, 0o140003045216, 0o150500643215, 0o160205413602,
    0o170205413620, 0o200305416320], [0, 1, 2, 3, 4, 5, 6, 7]⟩]

/-- The networks of the lemmas of part 24 are well formed and occur in no representation. -/
theorem dead24 : ∀ p ∈ lemmas24.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunk _
    (auts := auts)
    (prev :=
      [lemmas7.map (fun l => (l.n, l.code)),
       lemmas15.map (fun l => (l.n, l.code)),
       lemmas18.map (fun l => (l.n, l.code)),
       lemmas20.map (fun l => (l.n, l.code)),
       lemmas21.map (fun l => (l.n, l.code)),
       lemmas23.map (fun l => (l.n, l.code))])
    (refs :=
      [(2, 0), (4, 14), (5, 6), (5, 4), (5, 5), (1, 27), (0, 8), (1, 28), (1, 26), (5, 9), (3, 2),
       (4, 41), (5, 21), (4, 15), (5, 22), (1, 45), (5, 20)])
    (imports :=
      [(4, 0o222000020220000220200002220),
       (7, 0o224323020223320220222403220223044220310242240204234120),
       (7, 0o241243020332240340322201440322022240220322220304322240),
       (7, 0o221234020214430220422201130422023230220432220303422240),
       (7, 0o221434020212330220422201130422032230220442220403422230),
       (7, 0o332224040413420430223202120223024220320234240203224220),
       (6, 0o222340020322300240231002220210042420300341140),
       (7, 0o412443030243220120322202340322034240320322240404222230),
       (7, 0o232423020123230410324102240232034220230223420404412430),
       (7, 0o124443010323220240332203240322034440320322240404222230),
       (6, 0o322220040232300220322002440230022220400242430),
       (7, 0o224332020322420240232303220232042420130432410202242420),
       (7, 0o332224040132420410232402420243022420320232340203234220),
       (7, 0o214243020423220130432203230222024420320322240304222240),
       (7, 0o242342020243130320223402320232044220230314420202432420),
       (7, 0o242224020244310320224302320223023220320243240203144220),
       (7, 0o243224020244310320224304320232023220230243420203142420)])
    (CycleCode.dead_cons dead7 <|
      CycleCode.dead_cons dead15 <|
      CycleCode.dead_cons dead18 <|
      CycleCode.dead_cons dead20 <|
      CycleCode.dead_cons dead21 <|
      CycleCode.dead_cons dead23 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S2N1.RA1268
