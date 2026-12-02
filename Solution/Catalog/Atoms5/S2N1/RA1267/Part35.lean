/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S2N1.RA1267.Base
public import Solution.Catalog.Atoms5.S2N1.RA1267.Part8
public import Solution.Catalog.Atoms5.S2N1.RA1267.Part12
public import Solution.Catalog.Atoms5.S2N1.RA1267.Part18
public import Solution.Catalog.Atoms5.S2N1.RA1267.Part19
public import Solution.Catalog.Atoms5.S2N1.RA1267.Part20
public import Solution.Catalog.Atoms5.S2N1.RA1267.Part21
public import Solution.Catalog.Atoms5.S2N1.RA1267.Part22
public import Solution.Catalog.Atoms5.S2N1.RA1267.Part26
public import Solution.Catalog.Atoms5.S2N1.RA1267.Part28
public import Solution.Catalog.Atoms5.S2N1.RA1267.Part29
public import Solution.Catalog.Atoms5.S2N1.RA1267.Part30
public import Solution.Catalog.Atoms5.S2N1.RA1267.Part31
public import Solution.Catalog.Atoms5.S2N1.RA1267.Part33

/-!
# The refutation of $1267_{1316}$, part 35
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S2N1.RA1267

open Cslib.RelationAlgebra

/-- The lemmas of part 35. -/
def lemmas35 : List CycleCode.ChunkLemma :=
  [⟨7, 0o322342040231420220232202420223041420210332220402224130, 0, 1, 2, 3, [0o00100164370,
    0o10000064307, 0o20300007540, 0o20300007640, 0o30200012753, 0o40300347061, 0o50100045273], [0,
    1, 0, 1, 0, 0, 1, 0, 1, 0, 2, 2, 3, 4, 4, 5, 6, 5, 4, 4]⟩,
   ⟨7, 0o223243020244130220223404320223023220230314220204434420, 0, 1, 2, 2, [0o60300007352,
    0o20300007642, 0o70200013745], [0, 1, 2]⟩,
   ⟨7, 0o322342040231420220311202440222041120230331220402222430, 0, 1, 2, 3, [0o20300007540,
    0o20300007640, 0o100400674013, 0o110400670431, 0o120400070451, 0o120400070461, 0o130102360471,
    0o140500764013, 0o150000640317, 0o160005643017, 0o170000046327], [0, 0, 1, 2, 3, 1, 2, 3, 4,
    4, 5, 6, 7, 5, 6, 7, 8, 8, 9, 5, 10, 5, 10, 8]⟩,
   ⟨7, 0o422432030242340220224302320232032220320443440202342220, 0, 1, 2, 2, [0o20300007320,
    0o60300007562, 0o60300007350, 0o20300007542, 0o200100140275, 0o20300007630, 0o210001354067],
    [0, 1, 2, 2, 0, 3, 4, 5, 6]⟩]

/-- The networks of the lemmas of part 35 are well formed and occur in no representation. -/
theorem dead35 : ∀ p ∈ lemmas35.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunk _
    (auts := auts)
    (prev :=
      [lemmas8.map (fun l => (l.n, l.code)),
       lemmas12.map (fun l => (l.n, l.code)),
       lemmas18.map (fun l => (l.n, l.code)),
       lemmas19.map (fun l => (l.n, l.code)),
       lemmas20.map (fun l => (l.n, l.code)),
       lemmas21.map (fun l => (l.n, l.code)),
       lemmas22.map (fun l => (l.n, l.code)),
       lemmas26.map (fun l => (l.n, l.code)),
       lemmas28.map (fun l => (l.n, l.code)),
       lemmas29.map (fun l => (l.n, l.code)),
       lemmas30.map (fun l => (l.n, l.code)),
       lemmas31.map (fun l => (l.n, l.code)),
       lemmas33.map (fun l => (l.n, l.code))])
    (refs :=
      [(7, 0), (0, 2), (2, 0), (12, 4), (4, 3), (7, 1), (1, 0), (12, 3), (4, 0), (6, 1), (11, 1),
       (3, 29), (12, 6), (8, 8), (5, 37), (10, 5), (12, 8), (9, 22)])
    (imports :=
      [(6, 0o322440040224200220232002220130033410200322420),
       (5, 0o222300020223000220310002240200044120), (4, 0o222000020220000220200002220),
       (6, 0o312240040243200120312002340320024140300322240),
       (6, 0o223220020322200240223004220230022220400224430),
       (6, 0o221240020233200220123001410320024240200324220), (4, 0o232000020320000440400002230),
       (6, 0o242340020224100320223002220230043220200314420),
       (6, 0o322420040223400220213002220320034140200234220),
       (6, 0o422240030224300220223002220310023240200344120),
       (5, 0o242300020223000320210002220400044130),
       (7, 0o243112020224320320223404220223013220310144240302234140),
       (6, 0o342340040224200320213002220320043140200324220),
       (6, 0o222420020231400220232002420230031420400232430),
       (7, 0o423243030222430220321404240223022220320331240404434230),
       (6, 0o222420020231300220234002420230031420200243420),
       (6, 0o324240040322200240223003220220022220300324240),
       (7, 0o443242030322220340243204220322022340220324220402222230)])
    (CycleCode.dead_cons dead8 <|
      CycleCode.dead_cons dead12 <|
      CycleCode.dead_cons dead18 <|
      CycleCode.dead_cons dead19 <|
      CycleCode.dead_cons dead20 <|
      CycleCode.dead_cons dead21 <|
      CycleCode.dead_cons dead22 <|
      CycleCode.dead_cons dead26 <|
      CycleCode.dead_cons dead28 <|
      CycleCode.dead_cons dead29 <|
      CycleCode.dead_cons dead30 <|
      CycleCode.dead_cons dead31 <|
      CycleCode.dead_cons dead33 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S2N1.RA1267
