/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S2N1.RA1259.Base
public import Solution.Catalog.Atoms5.S2N1.RA1259.Part4
public import Solution.Catalog.Atoms5.S2N1.RA1259.Part6
public import Solution.Catalog.Atoms5.S2N1.RA1259.Part8
public import Solution.Catalog.Atoms5.S2N1.RA1259.Part9
public import Solution.Catalog.Atoms5.S2N1.RA1259.Part10
public import Solution.Catalog.Atoms5.S2N1.RA1259.Part11
public import Solution.Catalog.Atoms5.S2N1.RA1259.Part12

/-!
# The refutation of $1259_{1316}$, part 13
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S2N1.RA1259

open Cslib.RelationAlgebra

/-- The lemmas of part 13. -/
def lemmas13 : List CycleCode.ChunkLemma :=
  [⟨5, 0o224100020223000220230003220200014420, 0, 1, 2, 3, [0o00200432510, 0o10200432510,
    0o20500543210], [0, 1, 2]⟩,
   ⟨5, 0o414200030422000130210003220400022130, 0, 1, 2, 3, [0o30400250134, 0o40500503214,
    0o50500503214, 0o60500503214], [0, 1, 2, 3]⟩,
   ⟨5, 0o324100040223000220230003220200014420, 0, 1, 2, 2, [0o70300005321, 0o100400453021,
    0o110400251430, 0o120200301524], [0, 1, 2, 3]⟩,
   ⟨5, 0o213200020323000140210004220300024140, 0, 1, 2, 2, [0o130400451230, 0o140300305214,
    0o150400053412, 0o160400053412, 0o170300215430], [0, 1, 2, 3, 4]⟩,
   ⟨5, 0o232300020422000430210002220300042140, 0, 1, 2, 3, [0o130500531240, 0o200000421035,
    0o140000403215, 0o210100421053, 0o220000342015], [0, 1, 2, 3, 4]⟩,
   ⟨5, 0o232300020432000430210002420300042140, 0, 1, 2, 2, [0o220500542013, 0o230300415032,
    0o240300415032, 0o250200214530], [0, 1, 2, 3]⟩,
   ⟨5, 0o424100030223000220230003220200014420, 0, 1, 2, 2, [0o70300005321, 0o260300005341,
    0o270300305124, 0o150200031524, 0o230100321054], [0, 1, 2, 3, 4]⟩]

/-- The networks of the lemmas of part 13 are well formed and occur in no representation. -/
theorem dead13 : ∀ p ∈ lemmas13.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunk _
    (auts := auts)
    (prev :=
      [lemmas4.map (fun l => (l.n, l.code)),
       lemmas6.map (fun l => (l.n, l.code)),
       lemmas8.map (fun l => (l.n, l.code)),
       lemmas9.map (fun l => (l.n, l.code)),
       lemmas10.map (fun l => (l.n, l.code)),
       lemmas11.map (fun l => (l.n, l.code)),
       lemmas12.map (fun l => (l.n, l.code))])
    (refs :=
      [(3, 37), (1, 28), (6, 0), (6, 1), (6, 2), (6, 3), (6, 4), (4, 11), (6, 6), (6, 7), (6, 5),
       (6, 8), (5, 22), (0, 33), (6, 10), (6, 9), (6, 11), (6, 12), (5, 23), (6, 13), (6, 14),
       (3, 38), (2, 0), (5, 24)])
    (imports :=
      [(6, 0o221410020212300220123001110320032240200144220),
       (6, 0o224410020212300220123003110320032240200144220),
       (6, 0o322320040224100220223002220230043220200214420),
       (6, 0o112310010232200120322002440230042220300122440),
       (6, 0o221330020213200220423001130210044220300424140),
       (6, 0o241330020213200320423001130210044220300424140),
       (6, 0o244330020213200320423003130210044220300424140), (4, 0o222000020220000220200002220),
       (6, 0o331240040322200440322001240420022230200322220),
       (6, 0o222230020233200220322002440310024240300422140),
       (6, 0o322240040224100220223002220310023240200314120),
       (6, 0o231220020242200420223001320410022230300224140),
       (6, 0o323220040214200220423004130210023220400224130),
       (5, 0o222300020223000220310002240200044120),
       (6, 0o242410020232300320223002420310032240200144120),
       (6, 0o241410020242300320232001320220032420300142240),
       (6, 0o323210040213100220324004140220024220300113240),
       (6, 0o323120040213300220342004140220014320400242230),
       (6, 0o242230020332200340123002410420022230400424230),
       (6, 0o223230020234200220223004420210023220400424130),
       (6, 0o243230020234200320223004420210023220400424130),
       (6, 0o244310020224300320223003220320043240200144220), (4, 0o232000020320000440400002230),
       (6, 0o342230040224100320223002220230023220200414420)])
    (CycleCode.dead_cons dead4 <|
      CycleCode.dead_cons dead6 <|
      CycleCode.dead_cons dead8 <|
      CycleCode.dead_cons dead9 <|
      CycleCode.dead_cons dead10 <|
      CycleCode.dead_cons dead11 <|
      CycleCode.dead_cons dead12 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S2N1.RA1259
