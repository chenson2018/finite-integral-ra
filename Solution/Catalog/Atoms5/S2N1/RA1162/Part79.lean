/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S2N1.RA1162.Base
public import Solution.Catalog.Atoms5.S2N1.RA1162.Part36
public import Solution.Catalog.Atoms5.S2N1.RA1162.Part69
public import Solution.Catalog.Atoms5.S2N1.RA1162.Part75
public import Solution.Catalog.Atoms5.S2N1.RA1162.Part76
public import Solution.Catalog.Atoms5.S2N1.RA1162.Part77
public import Solution.Catalog.Atoms5.S2N1.RA1162.Part78

/-!
# The refutation of $1162_{1316}$, part 79
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S2N1.RA1162

open Cslib.RelationAlgebra

/-- The lemmas of part 79. -/
def lemmas79 : List CycleCode.ChunkLemma :=
  [⟨6, 0o221240020432100230422001430220022220200312220, 0, 1, 3, 1, [0o00000153046,
    0o10300506132, 0o20202145603, 0o30606024351], [0, 1, 2, 3]⟩,
   ⟨6, 0o234120020222200420243003220210012320400224130, 0, 1, 2, 4, [0o40300006540,
    0o50300006540, 0o40300006342, 0o60305136420, 0o70205134602, 0o100203154602, 0o110100314062,
    0o40100002064, 0o120606253140, 0o130503624510], [0, 1, 2, 3, 4, 5, 6, 0, 7, 0, 1, 8, 9]⟩]

/-- The networks of the lemmas of part 79 are well formed and occur in no representation. -/
theorem dead79 : ∀ p ∈ lemmas79.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunk _
    (auts := auts)
    (prev :=
      [lemmas36.map (fun l => (l.n, l.code)),
       lemmas69.map (fun l => (l.n, l.code)),
       lemmas75.map (fun l => (l.n, l.code)),
       lemmas76.map (fun l => (l.n, l.code)),
       lemmas77.map (fun l => (l.n, l.code)),
       lemmas78.map (fun l => (l.n, l.code))])
    (refs :=
      [(4, 3), (4, 2), (3, 3), (5, 0), (1, 1), (0, 0), (5, 3), (5, 1), (2, 9), (4, 4), (5, 2),
       (4, 8)])
    (imports :=
      [(6, 0o222210020242300220232002320130022410200142420),
       (6, 0o442210030322200340122002210220022220400122230),
       (7, 0o241423020221220320231401220442031430420221330204232220),
       (7, 0o433341030212320420431204130422042430220341220201222220),
       (4, 0o122000010220000220200002220), (4, 0o222000020220000220200002220),
       (7, 0o131242010332240440122301410322022240220322220102342210),
       (7, 0o132224010323420440213202220422024130220234220103222210),
       (7, 0o442132030123420310232402220422014430220432220102232210),
       (6, 0o423420030243200220212004320210034120200222120),
       (7, 0o341422040322210340312201240423032130240222220202124320),
       (7, 0o122443010323420240232102220222034420120332210404212230)])
    (CycleCode.dead_cons dead36 <|
      CycleCode.dead_cons dead69 <|
      CycleCode.dead_cons dead75 <|
      CycleCode.dead_cons dead76 <|
      CycleCode.dead_cons dead77 <|
      CycleCode.dead_cons dead78 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S2N1.RA1162
