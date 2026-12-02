/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S2N1.RA0399.Base
public import Solution.Catalog.Atoms5.S2N1.RA0399.Part1
public import Solution.Catalog.Atoms5.S2N1.RA0399.Part7
public import Solution.Catalog.Atoms5.S2N1.RA0399.Part10
public import Solution.Catalog.Atoms5.S2N1.RA0399.Part12
public import Solution.Catalog.Atoms5.S2N1.RA0399.Part13

/-!
# The refutation of $399_{1316}$, part 14
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S2N1.RA399

open Cslib.RelationAlgebra

/-- The lemmas of part 14. -/
def lemmas14 : List CycleCode.ChunkLemma :=
  [⟨6, 0o112240010213400120221002120110024210200331120, 0, 1, 2, 1, [0o00606542013], [0]⟩,
   ⟨6, 0o221320020423100230121001210320044240200211220, 0, 1, 1, 1, [0o10003024516,
    0o20103052461, 0o30003205416, 0o40004032516], [0, 1, 2, 3]⟩,
   ⟨6, 0o122120010212300220113002110210012120200244120, 0, 1, 1, 1, [0o50100102564,
    0o60100230165, 0o70606143205], [0, 1, 2, 0]⟩,
   ⟨6, 0o432110030213400420221002120110014210200131120, 0, 1, 2, 1, [0o100606542013,
    0o110606542031, 0o120505643120], [0, 1, 2]⟩,
   ⟨6, 0o244420020324100340212003220210033120100212110, 0, 1, 2, 2, [0o130505642013,
    0o140505640231, 0o150505643012, 0o160505643021], [0, 1, 2, 3]⟩]

/-- The networks of the lemmas of part 14 are well formed and occur in no representation. -/
theorem dead14 : ∀ p ∈ lemmas14.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunk _
    (auts := auts)
    (prev :=
      [lemmas1.map (fun l => (l.n, l.code)),
       lemmas7.map (fun l => (l.n, l.code)),
       lemmas10.map (fun l => (l.n, l.code)),
       lemmas12.map (fun l => (l.n, l.code)),
       lemmas13.map (fun l => (l.n, l.code))])
    (refs :=
      [(4, 0), (4, 2), (4, 1), (0, 22), (4, 3), (1, 0), (3, 0), (4, 5), (4, 16), (4, 15), (2, 11),
       (4, 19), (4, 20), (4, 18), (4, 21)])
    (imports :=
      [(7, 0o244212020124210310143203210112023310210124120202122120),
       (7, 0o113222010212210120213104120234022120340224440102113310),
       (7, 0o121342010221120220124301210213041220430313130102244410),
       (7, 0o112324010212340120212102120231042120340242440103311310),
       (7, 0o142234010122210310122402210134022210340422440103133310),
       (6, 0o221120020121400210241001220410011330300231140),
       (6, 0o112420010314200140212002120110033110200222120),
       (7, 0o113313010212210120213104120132042110120124410204112220),
       (7, 0o244212020421130330143203210112021310210114120202422120),
       (7, 0o444221030421310330142303210121021310120242210201141220),
       (7, 0o243121020321420340231404220221011420120231210101231210),
       (7, 0o324244040242240220214303320122022110120323210103342210),
       (7, 0o422444030224420220123402210121033210220334220103231210),
       (7, 0o324244040442240230314203340212022120110323110203322120),
       (7, 0o424244030442420230312403340221022120110332210203231120)])
    (CycleCode.dead_cons dead1 <|
      CycleCode.dead_cons dead7 <|
      CycleCode.dead_cons dead10 <|
      CycleCode.dead_cons dead12 <|
      CycleCode.dead_cons dead13 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S2N1.RA399
