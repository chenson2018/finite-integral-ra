/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S2N1.RA0758.Base
public import Solution.Catalog.Atoms5.S2N1.RA0758.Part0
public import Solution.Catalog.Atoms5.S2N1.RA0758.Part9
public import Solution.Catalog.Atoms5.S2N1.RA0758.Part23
public import Solution.Catalog.Atoms5.S2N1.RA0758.Part33
public import Solution.Catalog.Atoms5.S2N1.RA0758.Part35
public import Solution.Catalog.Atoms5.S2N1.RA0758.Part41
public import Solution.Catalog.Atoms5.S2N1.RA0758.Part48
public import Solution.Catalog.Atoms5.S2N1.RA0758.Part51
public import Solution.Catalog.Atoms5.S2N1.RA0758.Part53
public import Solution.Catalog.Atoms5.S2N1.RA0758.Part55
public import Solution.Catalog.Atoms5.S2N1.RA0758.Part56
public import Solution.Catalog.Atoms5.S2N1.RA0758.Part57
public import Solution.Catalog.Atoms5.S2N1.RA0758.Part58
public import Solution.Catalog.Atoms5.S2N1.RA0758.Part59
public import Solution.Catalog.Atoms5.S2N1.RA0758.Part60
public import Solution.Catalog.Atoms5.S2N1.RA0758.Part61

/-!
# The refutation of $758_{1316}$, part 62
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S2N1.RA758

open Cslib.RelationAlgebra

/-- The lemmas of part 62. -/
def lemmas62 : List CycleCode.ChunkLemma :=
  [⟨7, 0o231424020242120420214301320321032140210213220403241130, 0, 1, 2, 3, [0o01100061274,
    0o10503716540, 0o20100046170, 0o30000002647, 0o41100301674], [0, 1, 2, 3, 4]⟩,
   ⟨7, 0o331311040242210420214301320313042140120123110401144230, 0, 1, 3, 2, [0o50100104376,
    0o60000026407, 0o70100040376, 0o101300317540, 0o111100403675], [0, 1, 2, 1, 3, 4]⟩,
   ⟨7, 0o111321010114310110322101140143043210140242310301114340, 0, 1, 2, 2, [0o120300427163,
    0o130200003752], [0, 1, 1]⟩,
   ⟨7, 0o312112040341110140441302330241011320130111310402141430, 0, 1, 2, 2, [0o120300607325],
    [0]⟩,
   ⟨7, 0o433132030112430410122204110222012220430432230402422430, 0, 1, 3, 2, [0o140100513670,
    0o20300057160, 0o150500720615, 0o160300607315, 0o170206023715, 0o20100005271], [0, 1, 2, 3, 4,
    5, 1]⟩,
   ⟨7, 0o111342010112340110122201110222042220340342240302322340, 0, 1, 4, 2, [0o150200621705,
    0o160500716305, 0o170607123605, 0o200500702615, 0o20100026071, 0o20300007152], [0, 1, 2, 3, 4,
    5, 4]⟩,
   ⟨7, 0o143131010223310320421404230122014210240441220101132310, 0, 1, 4, 4, [0o210200030746,
    0o221106324071, 0o230100634071, 0o61200034716, 0o240400075021, 0o130200006720, 0o60200036704,
    0o210100021670, 0o250100064270, 0o61300027640], [0, 1, 2, 3, 4, 4, 5, 6, 7, 5, 6, 7, 5, 8, 7,
    5, 9, 5, 9]⟩,
   ⟨7, 0o143123010231210320123404410222011220340224240304132340, 0, 1, 2, 4, [0o160300617304,
    0o170206123704, 0o150500721604, 0o40100501674, 0o20100014270], [0, 1, 2, 0, 3, 4]⟩,
   ⟨7, 0o312213040121340110241202220431021330410141430404321130, 0, 1, 2, 2, [0o130200005742,
    0o261100304572], [0, 1]⟩,
   ⟨7, 0o231312020133310410213401420234044120220144420302133240, 0, 1, 2, 4, [0o130100006371,
    0o70100041376, 0o211300007514, 0o20100014370, 0o270100010574, 0o70300027146, 0o300302147053],
    [0, 1, 0, 2, 0, 3, 0, 4, 5, 6, 4, 4]⟩]

/-- The networks of the lemmas of part 62 are well formed and occur in no representation. -/
theorem dead62 : ∀ p ∈ lemmas62.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunk _
    (auts := auts)
    (prev :=
      [lemmas0.map (fun l => (l.n, l.code)),
       lemmas9.map (fun l => (l.n, l.code)),
       lemmas23.map (fun l => (l.n, l.code)),
       lemmas33.map (fun l => (l.n, l.code)),
       lemmas35.map (fun l => (l.n, l.code)),
       lemmas41.map (fun l => (l.n, l.code)),
       lemmas48.map (fun l => (l.n, l.code)),
       lemmas51.map (fun l => (l.n, l.code)),
       lemmas53.map (fun l => (l.n, l.code)),
       lemmas55.map (fun l => (l.n, l.code)),
       lemmas56.map (fun l => (l.n, l.code)),
       lemmas57.map (fun l => (l.n, l.code)),
       lemmas58.map (fun l => (l.n, l.code)),
       lemmas59.map (fun l => (l.n, l.code)),
       lemmas60.map (fun l => (l.n, l.code)),
       lemmas61.map (fun l => (l.n, l.code))])
    (refs :=
      [(8, 2), (9, 1), (11, 0), (3, 0), (10, 2), (0, 55), (2, 1), (14, 1), (13, 3), (1, 18),
       (13, 5), (15, 0), (6, 4), (13, 6), (7, 4), (5, 3), (13, 7), (2, 0), (12, 2), (4, 17),
       (14, 2), (14, 3), (13, 2), (11, 1), (12, 6)])
    (imports :=
      [(6, 0o441230030233400320234001420210024420300433140),
       (7, 0o221321020333120240213401420234044120220214420301233240),
       (5, 0o443300030244000320440004330200043320), (5, 0o134200010314000440310003140100023110),
       (6, 0o121320010442300230234001320340042440100243310),
       (6, 0o431210030443100430214001320310024140400113130),
       (5, 0o412300030314000140310002140300043140), (5, 0o321400040431000230410001430400031130),
       (6, 0o134240010224300420143003210210023320400344130),
       (6, 0o423320030314100240134004110340043440100213310),
       (6, 0o232130020214100420242002120230013320100412410), (4, 0o111000010430000130400001430),
       (6, 0o413430030242400120432004330120032410400432230),
       (6, 0o341210040314200340234001120340023440300123340),
       (6, 0o223340020323400240121004210210044220300331140),
       (7, 0o213334020423340130244204220121044310210443220303321140),
       (6, 0o341210040324300340432001230410023430400142130),
       (5, 0o213400020431000130410004430300031140),
       (7, 0o413144030142120110231204320341012440310311340303221140),
       (6, 0o341430040321200340431001230410031430400421130),
       (5, 0o331400040133000410310001440200034120), (5, 0o413100030234000120340004440300013340),
       (6, 0o122430010242100220143002310210032320400414130),
       (5, 0o343400040123000310410004230300034140),
       (7, 0o213242020433440130441204430241024320130331310302321440)])
    (CycleCode.dead_cons dead0 <|
      CycleCode.dead_cons dead9 <|
      CycleCode.dead_cons dead23 <|
      CycleCode.dead_cons dead33 <|
      CycleCode.dead_cons dead35 <|
      CycleCode.dead_cons dead41 <|
      CycleCode.dead_cons dead48 <|
      CycleCode.dead_cons dead51 <|
      CycleCode.dead_cons dead53 <|
      CycleCode.dead_cons dead55 <|
      CycleCode.dead_cons dead56 <|
      CycleCode.dead_cons dead57 <|
      CycleCode.dead_cons dead58 <|
      CycleCode.dead_cons dead59 <|
      CycleCode.dead_cons dead60 <|
      CycleCode.dead_cons dead61 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S2N1.RA758
