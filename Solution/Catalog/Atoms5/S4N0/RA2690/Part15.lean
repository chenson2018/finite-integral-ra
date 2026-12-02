/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S4N0.RA2690.Base
public import Solution.Catalog.Atoms5.S4N0.RA2690.Part4
public import Solution.Catalog.Atoms5.S4N0.RA2690.Part8
public import Solution.Catalog.Atoms5.S4N0.RA2690.Part11
public import Solution.Catalog.Atoms5.S4N0.RA2690.Part14

/-!
# The refutation of $2690_{3013}$, part 15
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S4N0.RA2690

open Cslib.RelationAlgebra

/-- The lemmas of part 15. -/
def lemmas15 : List CycleCode.ChunkLemma :=
  [⟨6, 0o434220040224300320243004220310024430200233120, 0, 1, 4, 4, [0o00303126450,
    0o10504602513, 0o20102530461], [0, 1, 2]⟩,
   ⟨6, 0o434430040244200320442004440210044420400322140, 0, 1, 4, 4, [0o30606503412,
    0o40503654120, 0o50100005362], [0, 1, 2]⟩,
   ⟨6, 0o244430020344300430442004440210044420400332140, 0, 1, 4, 4, [0o30400364512,
    0o60003051426, 0o50100004362], [0, 1, 2]⟩,
   ⟨6, 0o321420030422300240432001240230042320400232340, 0, 1, 4, 4, [0o70606540213,
    0o100606324105], [0, 1]⟩,
   ⟨6, 0o323420030322400230442003240210042420300242130, 0, 1, 4, 4, [0o110606341205], [0]⟩,
   ⟨6, 0o412240040234200120442002340210024420300422130, 0, 1, 4, 4, [0o120606315024,
    0o130606241035, 0o140403160524], [0, 1, 2]⟩]

/-- The networks of the lemmas of part 15 are well formed and occur in no representation. -/
theorem dead15 : ∀ p ∈ lemmas15.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunk _
    (auts := auts)
    (prev :=
      [lemmas4.map (fun l => (l.n, l.code)),
       lemmas8.map (fun l => (l.n, l.code)),
       lemmas11.map (fun l => (l.n, l.code)),
       lemmas14.map (fun l => (l.n, l.code))])
    (refs :=
      [(3, 0), (3, 1), (1, 0), (3, 3), (3, 2), (0, 1), (3, 4), (3, 11), (3, 10), (3, 12), (3, 17),
       (3, 16), (2, 5)])
    (imports :=
      [(7, 0o422233040344220230224102420214024220430324140203214320),
       (7, 0o232442020423420340122302210432043240230442320402232340),
       (7, 0o421223040324420230322401230342024230240242420403242440),
       (7, 0o243341020334440430224103320244034220440444440201414420),
       (7, 0o432442040244340320444302440442044440240434420102432410),
       (4, 0o344000030440000440300004430),
       (7, 0o244344020343140430424204440424033240420414240304424230),
       (7, 0o314141030321420130322404230342011230240442420301242430),
       (7, 0o111444010443220140223101420233043220440423340204213420),
       (7, 0o334143030344220330224304420234014220130424310203234320),
       (7, 0o344413030412420440232404120424042340120142210303244230),
       (7, 0o144433010321420430422404240342041230240342420103242410),
       (7, 0o432142040432240340441402340412012440240421120302442430)])
    (CycleCode.dead_cons dead4 <|
      CycleCode.dead_cons dead8 <|
      CycleCode.dead_cons dead11 <|
      CycleCode.dead_cons dead14 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S4N0.RA2690
