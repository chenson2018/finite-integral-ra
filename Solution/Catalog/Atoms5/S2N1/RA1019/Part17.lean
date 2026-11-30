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
public import Solution.Catalog.Atoms5.S2N1.RA1019.Part10
public import Solution.Catalog.Atoms5.S2N1.RA1019.Part13
public import Solution.Catalog.Atoms5.S2N1.RA1019.Part15
public import Solution.Catalog.Atoms5.S2N1.RA1019.Part16

/-!
# The refutation of $1019_{1316}$, part 17
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S2N1.RA1019

open Cslib.RelationAlgebra

/-- The lemmas of part 17. -/
def lemmas17 : List CycleCode.ChunkLemma :=
  [⟨7, 0o221142020211420220133201110211011420340334140302221340, 0, 1, 3, 1, [0o00500702453,
    0o00500702463, 0o10300267453, 0o20006035247, 0o00300207653, 0o00300207563, 0o30206032745], [0,
    0, 1, 2, 3, 4, 5, 6]⟩,
   ⟨7, 0o411122030111140110224301120231011220310213440202341120, 0, 1, 1, 1, [0o40103256074,
    0o10200631720, 0o50106035274, 0o60300007654], [0, 1, 2, 3]⟩,
   ⟨7, 0o133122010143110410223304320211014220110214110202141120, 0, 1, 1, 3, [0o70100360271,
    0o100104623170, 0o110103261570, 0o60300007530], [0, 1, 2, 3]⟩,
   ⟨7, 0o431122030111430410223101120231011220140234410202411320, 0, 1, 1, 1, [0o70200206731,
    0o120005640317], [0, 1]⟩,
   ⟨7, 0o231134020111410410223401120213011220130434110203134420, 0, 1, 1, 1, [0o51006531207,
    0o11300637425, 0o60000004607], [0, 1, 2]⟩,
   ⟨7, 0o123223010121120210422104230432021230240212420404212330, 0, 1, 1, 1, [0o130607253041],
    [0]⟩]

/-- The networks of the lemmas of part 17 are well formed and occur in no representation. -/
theorem dead17 : ∀ p ∈ lemmas17.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunk _
    (auts := auts)
    (prev :=
      [lemmas4.map (fun l => (l.n, l.code)),
       lemmas5.map (fun l => (l.n, l.code)),
       lemmas7.map (fun l => (l.n, l.code)),
       lemmas10.map (fun l => (l.n, l.code)),
       lemmas13.map (fun l => (l.n, l.code)),
       lemmas15.map (fun l => (l.n, l.code)),
       lemmas16.map (fun l => (l.n, l.code))])
    (refs :=
      [(4, 0), (5, 0), (2, 0), (6, 0), (6, 2), (6, 1), (0, 1), (3, 0), (1, 21), (6, 3), (6, 4),
       (6, 5)])
    (imports :=
      [(6, 0o421120030322100240412001230210012120100212110),
       (6, 0o124120010322100240142003210210012320100212110),
       (7, 0o212121020123230110121202210121014210420221230401421230),
       (7, 0o211322020133220110221101420241044220340221340202211320),
       (7, 0o211122020111220110343101140231011320140224410202211320),
       (7, 0o214131020131140110124203410121011210420413230101321210),
       (4, 0o441000030410000330100001110), (6, 0o412210030211200120112002110210021120300122140),
       (7, 0o422323030132420210212102420121042110420232230104211210),
       (7, 0o241331020114310310214201120142043110210443320101122110),
       (7, 0o313141040321230140123204210121011210320324240101421210),
       (7, 0o131141010134220410221101420233013220130321410201214420)])
    (CycleCode.dead_cons dead4 <|
      CycleCode.dead_cons dead5 <|
      CycleCode.dead_cons dead7 <|
      CycleCode.dead_cons dead10 <|
      CycleCode.dead_cons dead13 <|
      CycleCode.dead_cons dead15 <|
      CycleCode.dead_cons dead16 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S2N1.RA1019
