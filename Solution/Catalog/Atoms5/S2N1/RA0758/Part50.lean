/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S2N1.RA0758.Base
public import Solution.Catalog.Atoms5.S2N1.RA0758.Part14
public import Solution.Catalog.Atoms5.S2N1.RA0758.Part23
public import Solution.Catalog.Atoms5.S2N1.RA0758.Part26
public import Solution.Catalog.Atoms5.S2N1.RA0758.Part33
public import Solution.Catalog.Atoms5.S2N1.RA0758.Part36
public import Solution.Catalog.Atoms5.S2N1.RA0758.Part38
public import Solution.Catalog.Atoms5.S2N1.RA0758.Part39
public import Solution.Catalog.Atoms5.S2N1.RA0758.Part41
public import Solution.Catalog.Atoms5.S2N1.RA0758.Part43
public import Solution.Catalog.Atoms5.S2N1.RA0758.Part48
public import Solution.Catalog.Atoms5.S2N1.RA0758.Part49

/-!
# The refutation of $758_{1316}$, part 50
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S2N1.RA758

open Cslib.RelationAlgebra

/-- The lemmas of part 50. -/
def lemmas50 : List CycleCode.ChunkLemma :=
  [⟨7, 0o121232010433420230442301430234024320340432440102243310, 0, 1, 2, 2, [0o00000045027,
    0o00000045037], [0, 1]⟩,
   ⟨7, 0o222131020314230240331202140234013420340421440301423340, 0, 1, 2, 2, [0o10300617520,
    0o20304017325], [0, 1, 1]⟩,
   ⟨7, 0o232334020142340410232302320312042440210442120303342140, 0, 1, 1, 1, [0o31200015760,
    0o31200001746, 0o11500763510, 0o41000016507, 0o51200012760, 0o50200003751, 0o00000061407,
    0o30200006751, 0o10500752601, 0o60000035017, 0o30200005761, 0o40000006517], [0, 1, 2, 1, 3, 4,
    5, 6, 2, 7, 8, 0, 1, 2, 1, 7, 8, 9, 10, 7, 8, 11]⟩,
   ⟨7, 0o334112040133340410321403440221014220340141240302331340, 0, 1, 2, 4, [0o70300037154,
    0o41300057014, 0o100100051276, 0o111200026714], [0, 0, 0, 1, 1, 1, 2, 3]⟩,
   ⟨7, 0o442132030414430330241102120424013330240431220402413330, 0, 1, 2, 1, [0o10500763051,
    0o100000046517, 0o50200012756, 0o51300007451], [0, 1, 0, 2, 3]⟩,
   ⟨7, 0o141134010231220320234301420341011440320423340403241230, 0, 1, 1, 2, [0o121400072641,
    0o130200245731, 0o30300027613, 0o140607235461, 0o110200026730, 0o150607235461], [0, 1, 2, 3,
    4, 2, 5, 4, 2, 4]⟩]

/-- The networks of the lemmas of part 50 are well formed and occur in no representation. -/
theorem dead50 : ∀ p ∈ lemmas50.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunk _
    (auts := auts)
    (prev :=
      [lemmas14.map (fun l => (l.n, l.code)),
       lemmas23.map (fun l => (l.n, l.code)),
       lemmas26.map (fun l => (l.n, l.code)),
       lemmas33.map (fun l => (l.n, l.code)),
       lemmas36.map (fun l => (l.n, l.code)),
       lemmas38.map (fun l => (l.n, l.code)),
       lemmas39.map (fun l => (l.n, l.code)),
       lemmas41.map (fun l => (l.n, l.code)),
       lemmas43.map (fun l => (l.n, l.code)),
       lemmas48.map (fun l => (l.n, l.code)),
       lemmas49.map (fun l => (l.n, l.code))])
    (refs :=
      [(10, 0), (9, 3), (7, 3), (2, 0), (4, 0), (1, 0), (8, 0), (3, 1), (0, 0), (3, 0), (5, 14),
       (9, 4), (6, 4), (7, 7)])
    (imports :=
      [(5, 0o334100040231000420320003440100011210),
       (6, 0o332110040224300420412002230430013130400142430),
       (7, 0o213334020423340130244204220121044310210443220303321140),
       (5, 0o313400040123000110310004240300034140), (5, 0o334100040234000420340003440100013310),
       (5, 0o213400020431000130410004430300031140), (5, 0o321400040431000230410001430100031110),
       (5, 0o324400040413000230410003130100034110), (5, 0o331400040431000430410001430100031110),
       (5, 0o134200010314000440310003140100023110),
       (6, 0o124340010314200240134003110340043440300323340),
       (6, 0o413430030242400120432004330120032410400432230),
       (7, 0o434122030414130430421403130212013220340211140302432340),
       (7, 0o433122030414130430421404130212013220340211140302432340)])
    (CycleCode.dead_cons dead14 <|
      CycleCode.dead_cons dead23 <|
      CycleCode.dead_cons dead26 <|
      CycleCode.dead_cons dead33 <|
      CycleCode.dead_cons dead36 <|
      CycleCode.dead_cons dead38 <|
      CycleCode.dead_cons dead39 <|
      CycleCode.dead_cons dead41 <|
      CycleCode.dead_cons dead43 <|
      CycleCode.dead_cons dead48 <|
      CycleCode.dead_cons dead49 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S2N1.RA758
