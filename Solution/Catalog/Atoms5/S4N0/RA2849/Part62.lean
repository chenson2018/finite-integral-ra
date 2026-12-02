/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S4N0.RA2849.Base
public import Solution.Catalog.Atoms5.S4N0.RA2849.Part26
public import Solution.Catalog.Atoms5.S4N0.RA2849.Part36
public import Solution.Catalog.Atoms5.S4N0.RA2849.Part43
public import Solution.Catalog.Atoms5.S4N0.RA2849.Part50
public import Solution.Catalog.Atoms5.S4N0.RA2849.Part51
public import Solution.Catalog.Atoms5.S4N0.RA2849.Part61

/-!
# The refutation of $2849_{3013}$, part 62
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S4N0.RA2849

open Cslib.RelationAlgebra

/-- The lemmas of part 62. -/
def lemmas62 : List CycleCode.ChunkLemma :=
  [⟨4, 0o332000030320000330300002230, 0, 1, 3, 3, [0o00400041302, 0o10100013042, 0o00400041203,
    0o20400043210, 0o30300014230, 0o10100012043, 0o30300014320, 0o40300004321], [0, 1, 2, 3, 4, 5,
    6, 7]⟩,
   ⟨4, 0o333000030330000330200003320, 0, 1, 3, 4, [0o50200023410, 0o50200032410, 0o60000031204],
    [0, 1, 2]⟩,
   ⟨4, 0o343000030430000440400003340, 0, 1, 1, 2, [0o70000032014, 0o100000032014], [0, 1]⟩,
   ⟨4, 0o332000030320000330200002220, 0, 1, 4, 1, [0o110100032041, 0o120200032401], [0, 1]⟩,
   ⟨4, 0o322000030220000220300002230, 0, 1, 3, 3, [0o130200010432, 0o140200010432,
    0o150100031042, 0o130200010423, 0o160400041032, 0o170300034102, 0o200100010342,
    0o140200010423, 0o170300024103, 0o20100013240, 0o150100021043, 0o200100010243,
    0o210100031042], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]⟩]

/-- The networks of the lemmas of part 62 are well formed and occur in no representation. -/
theorem dead62 : ∀ p ∈ lemmas62.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunk _
    (auts := auts)
    (prev :=
      [lemmas26.map (fun l => (l.n, l.code)),
       lemmas36.map (fun l => (l.n, l.code)),
       lemmas43.map (fun l => (l.n, l.code)),
       lemmas50.map (fun l => (l.n, l.code)),
       lemmas51.map (fun l => (l.n, l.code)),
       lemmas61.map (fun l => (l.n, l.code))])
    (refs :=
      [(5, 0), (5, 1), (2, 0), (2, 1), (4, 0), (5, 2), (0, 3), (5, 3), (5, 4), (5, 5), (5, 6),
       (2, 5), (2, 6), (5, 11), (0, 1), (1, 8), (0, 0), (3, 6)])
    (imports :=
      [(5, 0o323100030333000230230003320200013320), (5, 0o333300030233000320320003330100033210),
       (5, 0o223300020332000230320003330300032230), (5, 0o333300030233000320320003330200033220),
       (4, 0o333000030330000330300003330), (5, 0o313300030233000120430003340200033320),
       (5, 0o333200030324000330320003230300024230), (5, 0o334300030343000330410004440200033120),
       (5, 0o334400030344000330410004440200044120), (5, 0o323300030233000220420003340100033210),
       (5, 0o342300030423000440410002240200033120), (5, 0o332200030322000330210002220300022130),
       (5, 0o332200030322000330310002230300022130), (5, 0o224300020332000230320004330100032210),
       (5, 0o332200030322000330220002220300022230), (5, 0o322300030332000230320002330200032220),
       (5, 0o323200030232000220430003340200022320), (5, 0o224300020332000230320004330400032240)])
    (CycleCode.dead_cons dead26 <|
      CycleCode.dead_cons dead36 <|
      CycleCode.dead_cons dead43 <|
      CycleCode.dead_cons dead50 <|
      CycleCode.dead_cons dead51 <|
      CycleCode.dead_cons dead61 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S4N0.RA2849
