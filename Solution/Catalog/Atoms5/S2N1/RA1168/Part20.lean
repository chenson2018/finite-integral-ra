/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S2N1.RA1168.Base
public import Solution.Catalog.Atoms5.S2N1.RA1168.Part2
public import Solution.Catalog.Atoms5.S2N1.RA1168.Part3
public import Solution.Catalog.Atoms5.S2N1.RA1168.Part11
public import Solution.Catalog.Atoms5.S2N1.RA1168.Part15
public import Solution.Catalog.Atoms5.S2N1.RA1168.Part17
public import Solution.Catalog.Atoms5.S2N1.RA1168.Part19

/-!
# The refutation of $1168_{1316}$, part 20
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S2N1.RA1168

open Cslib.RelationAlgebra

/-- The lemmas of part 20. -/
def lemmas20 : List CycleCode.ChunkLemma :=
  [⟨6, 0o211310020342400140234001320230042420200133420, 0, 1, 2, 2, [0o01000541236,
    0o11400261543, 0o20000012036], [0, 1, 2]⟩,
   ⟨6, 0o341320040143200310231001320210044420300221140, 0, 1, 2, 2, [0o30400264105,
    0o41100245163, 0o51100054261, 0o61100540261], [0, 0, 1, 2, 3]⟩,
   ⟨6, 0o421130030244200220134001310320013440200423220, 0, 1, 2, 2, [0o71505630412,
    0o100404263150], [0, 1]⟩,
   ⟨6, 0o242220020224400320222002220220023220400232230, 0, 1, 2, 4, [0o110300006320,
    0o110300006520, 0o121101453062, 0o130300016053], [0, 1, 2, 3]⟩,
   ⟨6, 0o222440020423300230222002220220034220400342230, 0, 1, 4, 2, [0o140404561320], [0]⟩,
   ⟨5, 0o223300020221000220210004220400041130, 0, 1, 2, 4, [0o150000043215, 0o160400053241,
    0o160400052341], [0, 1, 2]⟩]

/-- The networks of the lemmas of part 20 are well formed and occur in no representation. -/
theorem dead20 : ∀ p ∈ lemmas20.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunk _
    (auts := auts)
    (prev :=
      [lemmas2.map (fun l => (l.n, l.code)),
       lemmas3.map (fun l => (l.n, l.code)),
       lemmas11.map (fun l => (l.n, l.code)),
       lemmas15.map (fun l => (l.n, l.code)),
       lemmas17.map (fun l => (l.n, l.code)),
       lemmas19.map (fun l => (l.n, l.code))])
    (refs :=
      [(5, 0), (4, 11), (1, 19), (3, 4), (5, 1), (4, 12), (4, 13), (2, 8), (5, 3), (0, 0), (5, 2),
       (1, 18), (5, 4), (5, 5), (5, 7)])
    (imports :=
      [(7, 0o142342010241130320234202320232041420220313420202422220),
       (6, 0o321420040242100220323001340210032220400214130),
       (5, 0o224200020324000240320003240200023220),
       (6, 0o332110040322300440324002240340012240200143320),
       (7, 0o122321010412320230342102140423042330230242220101214410),
       (6, 0o221230020413400230324001140320024240200433220),
       (6, 0o421340030233400220123001410320044240200334220),
       (7, 0o124311010123220210324103240222044220330123240301212440),
       (7, 0o432432030213120420123202110324034240120414210302223240),
       (4, 0o222000020220000220200002220),
       (7, 0o422342030223420220323202240232044220220334420202222220),
       (5, 0o342200040222000320220002220400022230),
       (7, 0o243423020242240320242304320224032320220222220204343220),
       (6, 0o411320030223100120221001220210044220300211140),
       (6, 0o211430020311400140222001120220031220300432240)])
    (CycleCode.dead_cons dead2 <|
      CycleCode.dead_cons dead3 <|
      CycleCode.dead_cons dead11 <|
      CycleCode.dead_cons dead15 <|
      CycleCode.dead_cons dead17 <|
      CycleCode.dead_cons dead19 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S2N1.RA1168
