/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S4N0.RA2689.Base
public import Solution.Catalog.Atoms5.S4N0.RA2689.Part4
public import Solution.Catalog.Atoms5.S4N0.RA2689.Part11

/-!
# The refutation of $2689_{3013}$, part 12
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S4N0.RA2689

open Cslib.RelationAlgebra

/-- The lemmas of part 12. -/
def lemmas12 : List CycleCode.ChunkLemma :=
  [⟨5, 0o443100040342000430210003420100012110, 0, 1, 1, 4, [0o00400451230, 0o10300005240,
    0o20100213054, 0o10100004150], [0, 1, 2, 3]⟩,
   ⟨5, 0o314400030142000110210004420400042140, 0, 1, 4, 3, [0o20500541203, 0o10100004352,
    0o30500540312, 0o40100004052, 0o50100240351, 0o60100004352], [0, 1, 2, 3, 4, 5]⟩]

/-- The networks of the lemmas of part 12 are well formed and occur in no representation. -/
theorem dead12 : ∀ p ∈ lemmas12.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunk _
    (auts := auts)
    (prev :=
      [lemmas4.map (fun l => (l.n, l.code)),
       lemmas11.map (fun l => (l.n, l.code))])
    (refs :=
      [(1, 0), (0, 0), (1, 1), (1, 2), (0, 5), (1, 3), (0, 1)])
    (imports :=
      [(6, 0o234410020433100340241004320310043430200111120), (4, 0o341000030410000440100001110),
       (6, 0o231440020414300340244001120110044410200434120),
       (6, 0o241330020434100440241001320410034440200311120), (4, 0o441000040410000440300001130),
       (6, 0o111320010432400140244001320440032440300244430), (4, 0o341000030410000440300001130)])
    (CycleCode.dead_cons dead4 <|
      CycleCode.dead_cons dead11 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S4N0.RA2689
