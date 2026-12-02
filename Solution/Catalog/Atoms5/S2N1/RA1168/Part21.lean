/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S2N1.RA1168.Base
public import Solution.Catalog.Atoms5.S2N1.RA1168.Part2
public import Solution.Catalog.Atoms5.S2N1.RA1168.Part7
public import Solution.Catalog.Atoms5.S2N1.RA1168.Part13
public import Solution.Catalog.Atoms5.S2N1.RA1168.Part16
public import Solution.Catalog.Atoms5.S2N1.RA1168.Part17
public import Solution.Catalog.Atoms5.S2N1.RA1168.Part18
public import Solution.Catalog.Atoms5.S2N1.RA1168.Part19
public import Solution.Catalog.Atoms5.S2N1.RA1168.Part20

/-!
# The refutation of $1168_{1316}$, part 21
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S2N1.RA1168

open Cslib.RelationAlgebra

/-- The lemmas of part 21. -/
def lemmas21 : List CycleCode.ChunkLemma :=
  [⟨5, 0o113200010424000130210004220300023140, 0, 1, 2, 2, [0o00400453102, 0o10400450231,
    0o20300035214], [0, 1, 2]⟩,
   ⟨5, 0o324400040342000240210003320100032110, 0, 1, 2, 3, [0o30300245031, 0o40300145032,
    0o51000043125, 0o60100234051], [0, 1, 2, 3]⟩,
   ⟨5, 0o224400020222000220220003220400032230, 0, 1, 2, 4, [0o70300005320, 0o101400053214,
    0o101400052314], [0, 1, 2]⟩,
   ⟨5, 0o422200030222000220220002220400022230, 0, 1, 3, 3, [0o110200041503, 0o120100413250], [0,
    1]⟩]

/-- The networks of the lemmas of part 21 are well formed and occur in no representation. -/
theorem dead21 : ∀ p ∈ lemmas21.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunk _
    (auts := auts)
    (prev :=
      [lemmas2.map (fun l => (l.n, l.code)),
       lemmas7.map (fun l => (l.n, l.code)),
       lemmas13.map (fun l => (l.n, l.code)),
       lemmas16.map (fun l => (l.n, l.code)),
       lemmas17.map (fun l => (l.n, l.code)),
       lemmas18.map (fun l => (l.n, l.code)),
       lemmas19.map (fun l => (l.n, l.code)),
       lemmas20.map (fun l => (l.n, l.code))])
    (refs :=
      [(6, 8), (7, 2), (4, 11), (1, 6), (7, 1), (2, 0), (5, 1), (0, 0), (7, 4), (3, 3), (7, 3)])
    (imports :=
      [(6, 0o213210020422400130244004220320022340100133210),
       (6, 0o421130030244200220134001310320013440200423220),
       (6, 0o321420040242100220323001340210032220400214130),
       (6, 0o211420020143400110223001320210034220400234130),
       (6, 0o341320040143200310231001320210044420300221140),
       (5, 0o432100030342000440230002320400012430),
       (6, 0o421320030422400230424001230210042220300233140), (4, 0o222000020220000220200002220),
       (6, 0o222440020423300230222002220220034220400342230),
       (5, 0o212400020442000130410002330200032120),
       (6, 0o242220020224400320222002220220023220400232230)])
    (CycleCode.dead_cons dead2 <|
      CycleCode.dead_cons dead7 <|
      CycleCode.dead_cons dead13 <|
      CycleCode.dead_cons dead16 <|
      CycleCode.dead_cons dead17 <|
      CycleCode.dead_cons dead18 <|
      CycleCode.dead_cons dead19 <|
      CycleCode.dead_cons dead20 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S2N1.RA1168
