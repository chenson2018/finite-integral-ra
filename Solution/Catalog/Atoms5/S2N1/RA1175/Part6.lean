/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S2N1.RA1175.Base
public import Solution.Catalog.Atoms5.S2N1.RA1175.Part0
public import Solution.Catalog.Atoms5.S2N1.RA1175.Part2
public import Solution.Catalog.Atoms5.S2N1.RA1175.Part3
public import Solution.Catalog.Atoms5.S2N1.RA1175.Part4
public import Solution.Catalog.Atoms5.S2N1.RA1175.Part5

/-!
# The refutation of $1175_{1316}$, part 6
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S2N1.RA1175

open Cslib.RelationAlgebra

/-- The lemmas of part 6. -/
def lemmas6 : List CycleCode.ChunkLemma :=
  [⟨5, 0o432100030421000430210002220300011140, 0, 1, 1, 3, [0o00000043215, 0o10400154320], [0,
    1]⟩,
   ⟨7, 0o434132030241220420314203340222011120340423240202222320, 0, 1, 3, 2, [0o20000234607,
    0o00100046370], [0, 1]⟩,
   ⟨7, 0o214242020132320110232303420231022420230342420202241420, 0, 1, 2, 2, [0o30300567102,
    0o40300007650, 0o50200521743], [0, 1, 2]⟩,
   ⟨6, 0o214420020322400140223003220310032240200234120, 0, 1, 2, 2, [0o60300316524,
    0o70400063140], [0, 1]⟩,
   ⟨6, 0o322320040314300240423002130420043230200244220, 0, 1, 2, 2, [0o40300006520,
    0o100201352604, 0o110505630214], [0, 1, 2]⟩,
   ⟨7, 0o224341020234310220222403420232043220220342420301132240, 0, 1, 1, 2, [0o120300367214,
    0o130100415670], [0, 1]⟩,
   ⟨7, 0o134242010231340420234203420212021420120343110402322230, 0, 1, 2, 2, [0o120400476320],
    [0]⟩,
   ⟨7, 0o243224020224230320214104220324023140230223220203413420, 0, 1, 2, 2, [0o120200035761,
    0o131300167024], [0, 1]⟩,
   ⟨7, 0o221342020442320230143201310214042320420344130202223220, 0, 1, 2, 2, [0o40300007650,
    0o141300647103, 0o120200125760], [0, 1, 2, 1]⟩,
   ⟨6, 0o222240020423100230422002230410024230300312140, 0, 1, 1, 2, [0o120100342165,
    0o130100514260, 0o120100231465], [0, 1, 2, 1]⟩]

/-- The networks of the lemmas of part 6 are well formed and occur in no representation. -/
theorem dead6 : ∀ p ∈ lemmas6.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunk _
    (auts := auts)
    (prev :=
      [lemmas0.map (fun l => (l.n, l.code)),
       lemmas2.map (fun l => (l.n, l.code)),
       lemmas3.map (fun l => (l.n, l.code)),
       lemmas4.map (fun l => (l.n, l.code)),
       lemmas5.map (fun l => (l.n, l.code))])
    (refs :=
      [(3, 0), (4, 0), (4, 1), (2, 0), (1, 0), (4, 2), (4, 3), (2, 2), (0, 5), (4, 6), (4, 7),
       (4, 8), (3, 1)])
    (imports :=
      [(5, 0o432200030422000430220002220400022230),
       (6, 0o422230030444100230431002330410023430100411110),
       (6, 0o211440020432200130422001430210032220300322140),
       (6, 0o243220020342200340222004320220022220400222230), (4, 0o222000020220000220200002220),
       (6, 0o232130020244200420224002320310013240200423120),
       (7, 0o422213030241240220234202320214021420420123130204323220),
       (5, 0o222200020243000220220002320400024230),
       (7, 0o243223020242340320242304320221022320210242220404341130),
       (7, 0o222233020324210240342402240224023320410422230304133140),
       (6, 0o342320040234200320422002430220043220200222220),
       (6, 0o222240020432300230241002420310022340100341110),
       (6, 0o243210020342100340221004320210022220400111130)])
    (CycleCode.dead_cons dead0 <|
      CycleCode.dead_cons dead2 <|
      CycleCode.dead_cons dead3 <|
      CycleCode.dead_cons dead4 <|
      CycleCode.dead_cons dead5 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S2N1.RA1175
