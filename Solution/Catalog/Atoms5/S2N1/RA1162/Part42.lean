/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S2N1.RA1162.Base
public import Solution.Catalog.Atoms5.S2N1.RA1162.Part8
public import Solution.Catalog.Atoms5.S2N1.RA1162.Part9
public import Solution.Catalog.Atoms5.S2N1.RA1162.Part11
public import Solution.Catalog.Atoms5.S2N1.RA1162.Part13
public import Solution.Catalog.Atoms5.S2N1.RA1162.Part23
public import Solution.Catalog.Atoms5.S2N1.RA1162.Part25
public import Solution.Catalog.Atoms5.S2N1.RA1162.Part27
public import Solution.Catalog.Atoms5.S2N1.RA1162.Part28
public import Solution.Catalog.Atoms5.S2N1.RA1162.Part29
public import Solution.Catalog.Atoms5.S2N1.RA1162.Part34
public import Solution.Catalog.Atoms5.S2N1.RA1162.Part36
public import Solution.Catalog.Atoms5.S2N1.RA1162.Part39

/-!
# The refutation of $1162_{1316}$, part 42
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S2N1.RA1162

open Cslib.RelationAlgebra

/-- The lemmas of part 42. -/
def lemmas42 : List CycleCode.ChunkLemma :=
  [⟨7, 0o214213020312220140423203130432022230420124430204222220, 0, 1, 1, 2, [0o00300007652,
    0o10100413270, 0o20100241570, 0o30206102754, 0o40607602154], [0, 1, 1, 1, 2, 2, 3, 4]⟩,
   ⟨7, 0o321443040222230220322201240222032220120322210404422230, 0, 1, 1, 1, [0o51300527043,
    0o61300027143, 0o70005206147, 0o100200210734, 0o110300527034, 0o120000354627, 0o130005201647,
    0o141607605134, 0o150607210534], [0, 1, 1, 2, 3, 3, 3, 3, 3, 4, 5, 4, 6, 7, 8]⟩,
   ⟨7, 0o234222020414230430212203120422023130420222230402422230, 0, 1, 4, 4, [0o161303457061,
    0o160304327160], [0, 1]⟩,
   ⟨7, 0o243222020141320310242204320122021310240242220302222340, 0, 1, 3, 3, [0o161304357160,
    0o160303427061], [0, 1]⟩]

/-- The networks of the lemmas of part 42 are well formed and occur in no representation. -/
theorem dead42 : ∀ p ∈ lemmas42.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunk _
    (auts := auts)
    (prev :=
      [lemmas8.map (fun l => (l.n, l.code)),
       lemmas9.map (fun l => (l.n, l.code)),
       lemmas11.map (fun l => (l.n, l.code)),
       lemmas13.map (fun l => (l.n, l.code)),
       lemmas23.map (fun l => (l.n, l.code)),
       lemmas25.map (fun l => (l.n, l.code)),
       lemmas27.map (fun l => (l.n, l.code)),
       lemmas28.map (fun l => (l.n, l.code)),
       lemmas29.map (fun l => (l.n, l.code)),
       lemmas34.map (fun l => (l.n, l.code)),
       lemmas36.map (fun l => (l.n, l.code)),
       lemmas39.map (fun l => (l.n, l.code))])
    (refs :=
      [(10, 0), (1, 7), (11, 1), (0, 45), (7, 15), (5, 1), (6, 5), (3, 23), (8, 0), (6, 34),
       (4, 15), (9, 37), (2, 13), (11, 8), (11, 21)])
    (imports :=
      [(4, 0o222000020220000220200002220), (6, 0o342220040432200330422002430220022220100222210),
       (6, 0o242320020342200340222002320220042220100222210),
       (7, 0o132221010232240420212202420322022140320222240301322240),
       (7, 0o214233020321210140222203220422021230240422220304122340),
       (6, 0o224220020422200230122003210220022220400222230),
       (6, 0o214220020412200130122003110220022220400222230),
       (7, 0o234222020231230420432103430421021430210222220402411130),
       (6, 0o124220010412200230122003110220022220400222230),
       (6, 0o223220020422200230142004210220022320400222230),
       (6, 0o241230020242200320222001320420022230400422230),
       (7, 0o232422020213240420342102140321034340210222220302311140),
       (7, 0o212133020443120130342202340222014320220412220304222240),
       (7, 0o311244040122220110422201230422022230220322220403222230),
       (7, 0o212242020412320130342202140423022330240342220202224320)])
    (CycleCode.dead_cons dead8 <|
      CycleCode.dead_cons dead9 <|
      CycleCode.dead_cons dead11 <|
      CycleCode.dead_cons dead13 <|
      CycleCode.dead_cons dead23 <|
      CycleCode.dead_cons dead25 <|
      CycleCode.dead_cons dead27 <|
      CycleCode.dead_cons dead28 <|
      CycleCode.dead_cons dead29 <|
      CycleCode.dead_cons dead34 <|
      CycleCode.dead_cons dead36 <|
      CycleCode.dead_cons dead39 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S2N1.RA1162
