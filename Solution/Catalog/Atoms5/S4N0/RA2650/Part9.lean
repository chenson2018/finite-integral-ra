/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S4N0.RA2650.Base
public import Solution.Catalog.Atoms5.S4N0.RA2650.Part7
public import Solution.Catalog.Atoms5.S4N0.RA2650.Part8

/-!
# The refutation of $2650_{3013}$, part 9
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S4N0.RA2650

open Cslib.RelationAlgebra

/-- The lemmas of part 9. -/
def lemmas9 : List CycleCode.ChunkLemma :=
  [⟨6, 0o234220020412200340111004110110022110200221120, 0, 1, 1, 3, [0o00105312460,
    0o10301306542, 0o20400064102, 0o30301256043, 0o40102153460, 0o50400064130], [0, 1, 2, 2, 3, 4,
    5, 5]⟩,
   ⟨6, 0o243220020112200410114003110410022140200224120, 0, 1, 3, 3, [0o21000020156,
    0o50400061024, 0o60300346521, 0o50400060134, 0o70105120463, 0o100400065013], [0, 1, 0, 2, 3,
    3, 4, 5]⟩]

/-- The networks of the lemmas of part 9 are well formed and occur in no representation. -/
theorem dead9 : ∀ p ∈ lemmas9.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunk _
    (auts := auts)
    (prev :=
      [lemmas7.map (fun l => (l.n, l.code)),
       lemmas8.map (fun l => (l.n, l.code))])
    (refs :=
      [(1, 0), (1, 2), (0, 0), (1, 3), (1, 1), (0, 1), (1, 5), (1, 4), (0, 2)])
    (imports :=
      [(7, 0o324212030114410210123204110121024210320143230102121210),
       (7, 0o123221010143410210122103410432023240240242320101112410),
       (5, 0o431200040221000320210001220100021110),
       (7, 0o123221010441110240322303430112021210210212120401132140),
       (7, 0o141141010212320420324201130421012240120434210101221210),
       (5, 0o332100030242000320120002410100012210),
       (7, 0o423212040144110210321203430423024240320111230402123240),
       (7, 0o232214020422310340114102210234022120310134330204114120),
       (5, 0o433200040224000320240003220100024410)])
    (CycleCode.dead_cons dead7 <|
      CycleCode.dead_cons dead8 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S4N0.RA2650
