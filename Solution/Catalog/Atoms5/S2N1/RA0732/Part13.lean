/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S2N1.RA0732.Base
public import Solution.Catalog.Atoms5.S2N1.RA0732.Part10
public import Solution.Catalog.Atoms5.S2N1.RA0732.Part12

/-!
# The refutation of $732_{1316}$, part 13
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S2N1.RA732

open Cslib.RelationAlgebra

/-- The lemmas of part 13. -/
def lemmas13 : List CycleCode.ChunkLemma :=
  [⟨4, 0o432000030420000430100002210, 0, 1, 3, 4, [0o00200002403, 0o10400043021], [0, 1]⟩,
   ⟨4, 0o244000020210000320300003140, 0, 1, 2, 4, [0o20100013240, 0o30300014302], [0, 1]⟩]

/-- The networks of the lemmas of part 13 are well formed and occur in no representation. -/
theorem dead13 : ∀ p ∈ lemmas13.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunk _
    (auts := auts)
    (prev :=
      [lemmas10.map (fun l => (l.n, l.code)),
       lemmas12.map (fun l => (l.n, l.code))])
    (refs :=
      [(0, 0), (1, 0), (1, 1), (1, 2)])
    (imports :=
      [(4, 0o223000020410000230200004120), (5, 0o444400030243000320210003320400034130),
       (5, 0o323300040244000220110004310200043120), (5, 0o333200040224000420420004230100023210)])
    (CycleCode.dead_cons dead10 <|
      CycleCode.dead_cons dead12 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S2N1.RA732
