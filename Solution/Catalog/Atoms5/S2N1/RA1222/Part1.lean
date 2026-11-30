/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S2N1.RA1222.Base
public import Solution.Catalog.Atoms5.S2N1.RA1222.Part0

/-!
# The refutation of $1222_{1316}$, part 1
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S2N1.RA1222

open Cslib.RelationAlgebra

/-- The lemmas of part 1. -/
def lemmas1 : List CycleCode.ChunkLemma :=
  [⟨5, 0o331100040412000430310001140300012140, 0, 1, 1, 4, [0o00400452013, 0o10400452013], [0,
    1]⟩,
   ⟨5, 0o443200030412000330310004140300022140, 0, 1, 1, 4, [0o20400452013, 0o30400452013], [0,
    1]⟩]

/-- The networks of the lemmas of part 1 are well formed and occur in no representation. -/
theorem dead1 : ∀ p ∈ lemmas1.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunk _
    (auts := auts)
    (prev :=
      [lemmas0.map (fun l => (l.n, l.code))])
    (refs :=
      [(0, 2), (0, 3), (0, 7), (0, 8)])
    (imports :=
      [(6, 0o131130010114200410133001110420013430100424210),
       (6, 0o431130030114200410133001110420013430100424210),
       (6, 0o242340020114200310133002110420043430100324210),
       (6, 0o342340040114200310133002110420043430100324210)])
    (CycleCode.dead_cons dead0 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S2N1.RA1222
