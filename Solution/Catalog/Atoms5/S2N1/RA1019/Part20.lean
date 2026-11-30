/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S2N1.RA1019.Base
public import Solution.Catalog.Atoms5.S2N1.RA1019.Part4
public import Solution.Catalog.Atoms5.S2N1.RA1019.Part5
public import Solution.Catalog.Atoms5.S2N1.RA1019.Part7
public import Solution.Catalog.Atoms5.S2N1.RA1019.Part13
public import Solution.Catalog.Atoms5.S2N1.RA1019.Part15
public import Solution.Catalog.Atoms5.S2N1.RA1019.Part16
public import Solution.Catalog.Atoms5.S2N1.RA1019.Part17
public import Solution.Catalog.Atoms5.S2N1.RA1019.Part18
public import Solution.Catalog.Atoms5.S2N1.RA1019.Part19

/-!
# The refutation of $1019_{1316}$, part 20
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S2N1.RA1019

open Cslib.RelationAlgebra

/-- The lemmas of part 20. -/
def lemmas20 : List CycleCode.ChunkLemma :=
  [⟨7, 0o221332020211420220114201110214041120340433140302223340, 0, 1, 1, 1, [0o00000302647,
    0o10100352476, 0o21200530724, 0o00000302657, 0o21200430725, 0o20300257643, 0o30205024763], [0,
    1, 0, 2, 3, 4, 5, 6]⟩,
   ⟨7, 0o213144020434110130122104410112013210210312120303112140, 0, 1, 4, 3, [0o40300007362,
    0o40100006072, 0o50100423075, 0o50000420367], [0, 1, 2, 0, 1, 3]⟩,
   ⟨7, 0o311341040124120110322401240132043210230312420401232430, 0, 1, 1, 1, [0o50500760342,
    0o40200002763], [0, 1, 0, 1]⟩,
   ⟨7, 0o214143020311410140321203140423011230120331210104124210, 0, 1, 1, 3, [0o60300067245,
    0o70105142076], [0, 1]⟩,
   ⟨7, 0o244142020431420330223103420243011220310334340302214140, 0, 1, 1, 1, [0o100403576014,
    0o110203625740, 0o120303527640, 0o130607402653, 0o40000000317], [0, 1, 2, 3, 4, 4]⟩,
   ⟨7, 0o231134020111140410322101140342011240210412320103312110, 0, 1, 4, 1, [0o141400375216,
    0o40100006072, 0o141100041572, 0o40100005071, 0o150100645271], [0, 1, 1, 2, 3, 2, 3, 3, 4, 3,
    3]⟩,
   ⟨7, 0o111343010224320120211201220112043110240341120104222310, 0, 1, 1, 3, [0o40000002067,
    0o50000431267, 0o160100002673, 0o140200143760, 0o40100006173], [0, 1, 2, 3, 4, 3]⟩]

/-- The networks of the lemmas of part 20 are well formed and occur in no representation. -/
theorem dead20 : ∀ p ∈ lemmas20.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunk _
    (auts := auts)
    (prev :=
      [lemmas4.map (fun l => (l.n, l.code)),
       lemmas5.map (fun l => (l.n, l.code)),
       lemmas7.map (fun l => (l.n, l.code)),
       lemmas13.map (fun l => (l.n, l.code)),
       lemmas15.map (fun l => (l.n, l.code)),
       lemmas16.map (fun l => (l.n, l.code)),
       lemmas17.map (fun l => (l.n, l.code)),
       lemmas18.map (fun l => (l.n, l.code)),
       lemmas19.map (fun l => (l.n, l.code))])
    (refs :=
      [(3, 0), (2, 4), (4, 0), (7, 0), (0, 1), (8, 0), (8, 1), (6, 3), (7, 3), (1, 17), (1, 21),
       (1, 26), (8, 2), (5, 4), (0, 0)])
    (imports :=
      [(6, 0o421120030322100240412001230210012120100212110),
       (7, 0o323212040121210210121204210124021210120121210302123240),
       (6, 0o124120010322100240142003210210012320100212110),
       (7, 0o212321020321230140124202210321041240320223240101421210),
       (4, 0o441000030410000330100001110), (6, 0o211130020111300110234001120410011430200443120),
       (6, 0o412210030211200120112002110210021120400122130),
       (7, 0o431122030111430410223101120231011220140234410202411320),
       (7, 0o423342030122440210111204210244042120410331330402323130),
       (7, 0o324223040123420210122103210142024210210232320104212110),
       (7, 0o422323030132420210212102420121042110420232230104211210),
       (7, 0o212442020123320110122402210112034210240342120302232340),
       (6, 0o114310010211200120112003110210041120300122140),
       (7, 0o313141040321230140123204210121011210320324240101421210),
       (4, 0o411000030410000130400001130)])
    (CycleCode.dead_cons dead4 <|
      CycleCode.dead_cons dead5 <|
      CycleCode.dead_cons dead7 <|
      CycleCode.dead_cons dead13 <|
      CycleCode.dead_cons dead15 <|
      CycleCode.dead_cons dead16 <|
      CycleCode.dead_cons dead17 <|
      CycleCode.dead_cons dead18 <|
      CycleCode.dead_cons dead19 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S2N1.RA1019
