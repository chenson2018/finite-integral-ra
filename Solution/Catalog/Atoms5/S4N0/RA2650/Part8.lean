/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S4N0.RA2650.Base
public import Solution.Catalog.Atoms5.S4N0.RA2650.Part5
public import Solution.Catalog.Atoms5.S4N0.RA2650.Part7

/-!
# The refutation of $2650_{3013}$, part 8
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S4N0.RA2650

open Cslib.RelationAlgebra

/-- The lemmas of part 8. -/
def lemmas8 : List CycleCode.ChunkLemma :=
  [⟨7, 0o324212030114410210123204110121024210320143230102121210, 0, 1, 1, 1, [0o00400072450,
    0o10300157364], [0, 1]⟩,
   ⟨7, 0o141141010212320420324201130421012240120434210101221210, 0, 1, 3, 4, [0o20400075026,
    0o30305317640], [0, 1]⟩,
   ⟨7, 0o123221010143410210122103410432023240240242320101112410, 0, 1, 4, 3, [0o21000056127,
    0o00400071456, 0o40304307512], [0, 1, 2]⟩,
   ⟨7, 0o123221010441110240322303430112021210210212120401132140, 0, 1, 3, 1, [0o20400076215,
    0o20400072615, 0o50302057314], [0, 1, 2]⟩,
   ⟨7, 0o232214020422310340114102210234022120310134330204114120, 0, 1, 1, 1, [0o00000013207,
    0o02100043275], [0, 1]⟩,
   ⟨7, 0o423212040144110210321203430423024240320111230402123240, 0, 1, 1, 3, [0o00400076450,
    0o60500753124], [0, 1]⟩]

/-- The networks of the lemmas of part 8 are well formed and occur in no representation. -/
theorem dead8 : ∀ p ∈ lemmas8.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunk _
    (auts := auts)
    (prev :=
      [lemmas5.map (fun l => (l.n, l.code)),
       lemmas7.map (fun l => (l.n, l.code))])
    (refs :=
      [(1, 1), (0, 18), (1, 0), (0, 19), (0, 20), (0, 21), (0, 28)])
    (imports :=
      [(5, 0o332100030242000320120002410100012210),
       (7, 0o111122010412130140213101120114012110410213140202314120),
       (5, 0o431200040221000320210001220100021110),
       (7, 0o131122010241310320444101440243011420410234440202113120),
       (7, 0o113122010234340120411403340234014120430231340202444320),
       (7, 0o114122010132430110241404320113012410130241110202343320),
       (7, 0o113422010243340120414103440243043120310234430202413120)])
    (CycleCode.dead_cons dead5 <|
      CycleCode.dead_cons dead7 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S4N0.RA2650
