/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S2N1.RA0758.Base
public import Solution.Catalog.Atoms5.S2N1.RA0758.Part1
public import Solution.Catalog.Atoms5.S2N1.RA0758.Part23
public import Solution.Catalog.Atoms5.S2N1.RA0758.Part33
public import Solution.Catalog.Atoms5.S2N1.RA0758.Part38
public import Solution.Catalog.Atoms5.S2N1.RA0758.Part56
public import Solution.Catalog.Atoms5.S2N1.RA0758.Part58
public import Solution.Catalog.Atoms5.S2N1.RA0758.Part59
public import Solution.Catalog.Atoms5.S2N1.RA0758.Part60
public import Solution.Catalog.Atoms5.S2N1.RA0758.Part61
public import Solution.Catalog.Atoms5.S2N1.RA0758.Part63
public import Solution.Catalog.Atoms5.S2N1.RA0758.Part64
public import Solution.Catalog.Atoms5.S2N1.RA0758.Part65

/-!
# The refutation of $758_{1316}$, part 66
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S2N1.RA758

open Cslib.RelationAlgebra

/-- The lemmas of part 66. -/
def lemmas66 : List CycleCode.ChunkLemma :=
  [⟨7, 0o121133010311440240321301140413011230210431120404344130, 0, 1, 2, 2, [0o00300217463,
    0o10300007045, 0o21200130725], [0, 1, 1, 2, 2, 1, 1, 1]⟩,
   ⟨7, 0o112113010131440110443102430231011320120134410304311240, 0, 1, 2, 2, [0o00300207364,
    0o10300007135, 0o21200041725], [0, 1, 1, 2, 1, 1]⟩,
   ⟨7, 0o141313010212130320214101120442042130230113320104412410, 0, 1, 3, 3, [0o30000041207,
    0o41000050647, 0o31400074326, 0o31000050317, 0o50200006731, 0o41300037641, 0o60100030671,
    0o60100030571, 0o10000004317, 0o61100021470, 0o71100012074, 0o31000060317, 0o10100005270,
    0o50100004270, 0o50200005731], [0, 0, 0, 1, 2, 3, 4, 5, 6, 4, 7, 6, 4, 8, 8, 9, 9, 9, 10, 10,
    11, 12, 12, 12, 4, 13, 13, 4, 14, 14]⟩,
   ⟨7, 0o343124040412130330421104130244012220220211320403413230, 0, 1, 2, 3, [0o100100512074,
    0o110500701246, 0o10300007056, 0o121400075014, 0o130100612475, 0o140200046710, 0o150100642071,
    0o160000013647, 0o170100642071, 0o200100421076], [0, 1, 2, 3, 2, 4, 5, 6, 7, 8, 9, 8]⟩,
   ⟨7, 0o432334030421330430244102220212041320210443120303412140, 0, 1, 2, 2, [0o141200001724,
    0o210000006547, 0o221400672014], [0, 0, 1, 2]⟩,
   ⟨7, 0o231234020233120420212101420212024120210412120303212140, 0, 1, 1, 1, [0o50300007160,
    0o230400071306, 0o240103456271, 0o250400076201], [0, 1, 0, 2, 3]⟩,
   ⟨7, 0o142212010242130320214302320321022140210113220402441130, 0, 1, 2, 3, [0o10300007041,
    0o140000046327], [0, 0, 0, 1, 0, 0, 0]⟩]

/-- The networks of the lemmas of part 66 are well formed and occur in no representation. -/
theorem dead66 : ∀ p ∈ lemmas66.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunk _
    (auts := auts)
    (prev :=
      [lemmas1.map (fun l => (l.n, l.code)),
       lemmas23.map (fun l => (l.n, l.code)),
       lemmas33.map (fun l => (l.n, l.code)),
       lemmas38.map (fun l => (l.n, l.code)),
       lemmas56.map (fun l => (l.n, l.code)),
       lemmas58.map (fun l => (l.n, l.code)),
       lemmas59.map (fun l => (l.n, l.code)),
       lemmas60.map (fun l => (l.n, l.code)),
       lemmas61.map (fun l => (l.n, l.code)),
       lemmas63.map (fun l => (l.n, l.code)),
       lemmas64.map (fun l => (l.n, l.code)),
       lemmas65.map (fun l => (l.n, l.code))])
    (refs :=
      [(6, 5), (11, 0), (0, 34), (10, 0), (1, 1), (8, 0), (1, 0), (10, 2), (3, 15), (4, 21),
       (2, 1), (9, 16), (10, 4), (9, 15), (7, 1), (9, 18), (9, 17), (10, 5), (6, 19), (10, 1),
       (5, 7), (10, 8)])
    (imports :=
      [(6, 0o232130020214100420242002120230013320100412410), (4, 0o243000020430000330400004430),
       (6, 0o132240010443100430214002320310024140100313110),
       (5, 0o411300030214000120310001140300043140), (5, 0o412300030314000140310002140300043140),
       (4, 0o111000010430000130400001430), (5, 0o213400020431000130410004430300031140),
       (5, 0o213400020431000130410004430400031130),
       (6, 0o123240010244100220212004320210023120400312130),
       (6, 0o231410020321300440212001220210031120300142140),
       (5, 0o324400040413000230410003130100034110),
       (6, 0o214130020214100120242003120230013320100412410),
       (5, 0o321100040224000220320001240400013230),
       (6, 0o414420030212100120242003120230032320300212440),
       (5, 0o321400040431000230410001430400031130),
       (6, 0o414420030214100120242003120230033320300212440),
       (6, 0o211430020224100120442001230230033320100412410),
       (5, 0o341200040431000330410001430400021130),
       (6, 0o243440020422400330124004210310032240400333130),
       (5, 0o141400010134000310210001420300033140),
       (7, 0o241241020241420320234101320223021420420333230101214210),
       (5, 0o331100040243000420120001310400014230)])
    (CycleCode.dead_cons dead1 <|
      CycleCode.dead_cons dead23 <|
      CycleCode.dead_cons dead33 <|
      CycleCode.dead_cons dead38 <|
      CycleCode.dead_cons dead56 <|
      CycleCode.dead_cons dead58 <|
      CycleCode.dead_cons dead59 <|
      CycleCode.dead_cons dead60 <|
      CycleCode.dead_cons dead61 <|
      CycleCode.dead_cons dead63 <|
      CycleCode.dead_cons dead64 <|
      CycleCode.dead_cons dead65 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S2N1.RA758
