/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S4N0.RA2932.Base
public import Solution.Catalog.Atoms5.S4N0.RA2932.Part3
public import Solution.Catalog.Atoms5.S4N0.RA2932.Part4

/-!
# The refutation of $2932_{3013}$, part 7
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S4N0.RA2932

open Cslib.RelationAlgebra

/-- The lemmas of part 7. -/
def lemmas7 : List CycleCode.ChunkLemma :=
  [⟨5, 0o142100010234000420310002330200014120, 0, 1, 3, 3, [0o00500502314], [0]⟩,
   ⟨5, 0o342100030214000420310002130200014120, 0, 1, 3, 3, [0o10500502314], [0]⟩,
   ⟨5, 0o124100010241000220310004430200011120, 0, 1, 3, 3, [0o20300005143], [0]⟩,
   ⟨5, 0o341200030241000420310001430200021120, 0, 1, 3, 3, [0o30500512340], [0]⟩,
   ⟨5, 0o124300010243000220330004430200033320, 0, 1, 1, 3, [0o20300005143], [0]⟩,
   ⟨5, 0o344200030442000440330004430100022310, 0, 1, 1, 4, [0o40200312540, 0o40200412530,
    0o20100002153, 0o20100002154, 0o50000104325], [0, 1, 2, 2, 3, 3, 4]⟩,
   ⟨5, 0o124100010241000220130004410200011320, 0, 1, 3, 3, [0o20300005143], [0]⟩]

/-- The networks of the lemmas of part 7 are well formed and occur in no representation. -/
theorem dead7 : ∀ p ∈ lemmas7.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunk _
    (auts := auts)
    (prev :=
      [lemmas3.map (fun l => (l.n, l.code)),
       lemmas4.map (fun l => (l.n, l.code))])
    (refs :=
      [(1, 8), (1, 14), (0, 2), (1, 31), (1, 55), (1, 56)])
    (imports :=
      [(6, 0o321320030142100210234001420310032330200214120),
       (6, 0o324320030142100210234004420130032310200214320), (4, 0o344000030440000440100004410),
       (6, 0o324230030341200230241004420310021430200321120),
       (6, 0o441320040344100430243001420310034430200213120),
       (6, 0o144340010223100420344004230440033440400414440)])
    (CycleCode.dead_cons dead3 <|
      CycleCode.dead_cons dead4 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S4N0.RA2932
