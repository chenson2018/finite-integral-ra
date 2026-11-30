/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S4N0.RA2903.Base
public import Solution.Catalog.Atoms5.S4N0.RA2903.Part4
public import Solution.Catalog.Atoms5.S4N0.RA2903.Part8

/-!
# The refutation of $2903_{3013}$, part 9
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S4N0.RA2903

open Cslib.RelationAlgebra

/-- The lemmas of part 9. -/
def lemmas9 : List CycleCode.ChunkLemma :=
  [⟨5, 0o442100040331000430210002320100011110, 0, 1, 1, 4, [0o00400254130, 0o01300315240], [0,
    1]⟩,
   ⟨5, 0o243100020331000430210003320100011110, 0, 1, 1, 4, [0o01100324150, 0o11300005430,
    0o02500512430], [0, 1, 2]⟩]

/-- The networks of the lemmas of part 9 are well formed and occur in no representation. -/
theorem dead9 : ∀ p ∈ lemmas9.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunk _
    (auts := auts)
    (prev :=
      [lemmas4.map (fun l => (l.n, l.code)),
       lemmas8.map (fun l => (l.n, l.code))])
    (refs :=
      [(1, 0), (0, 0)])
    (imports :=
      [(6, 0o242310020344100430241002420310034430100111110), (4, 0o441000040410000440100001110)])
    (CycleCode.dead_cons dead4 <|
      CycleCode.dead_cons dead8 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S4N0.RA2903
