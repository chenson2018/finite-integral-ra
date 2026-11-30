/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S2N1.RA1220.Base
public import Solution.Catalog.Atoms5.S2N1.RA1220.Part0

/-!
# The refutation of $1220_{1316}$, part 1
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S2N1.RA1220

open Cslib.RelationAlgebra

/-- The lemmas of part 1. -/
def lemmas1 : List CycleCode.ChunkLemma :=
  [⟨5, 0o222200020111000210110002110400021130, 0, 1, 1, 2, [0o00500510243, 0o00500510342,
    0o10500510342], [0, 1, 2]⟩,
   ⟨5, 0o331100040412000430310001140300012140, 0, 1, 1, 4, [0o20400452013, 0o30400452013], [0,
    1]⟩,
   ⟨5, 0o332300040111000410110002110400041130, 0, 1, 1, 2, [0o40500510342, 0o40500510243,
    0o50500503241, 0o60100403251], [0, 1, 2, 3]⟩,
   ⟨5, 0o443200030412000330310004140300022140, 0, 1, 1, 4, [0o70400452013, 0o100400452013], [0,
    1]⟩]

/-- The networks of the lemmas of part 1 are well formed and occur in no representation. -/
theorem dead1 : ∀ p ∈ lemmas1.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunk _
    (auts := auts)
    (prev :=
      [lemmas0.map (fun l => (l.n, l.code))])
    (refs :=
      [(0, 0), (0, 1), (0, 2), (0, 3), (0, 6), (0, 8), (0, 7), (0, 19), (0, 20)])
    (imports :=
      [(6, 0o214430020412100130121003110210032220200411120),
       (6, 0o213430020412100130121004110210032220200411120),
       (6, 0o131130010114200410133001110420013430100424210),
       (6, 0o431130030114200410133001110420013430100424210),
       (6, 0o213440020412100130141004110410032330300311140),
       (6, 0o133420010114300410141004110410033330200241120),
       (6, 0o333420040111300410141004110410031330200241120),
       (6, 0o242340020114200310133002110420043430100324210),
       (6, 0o342340040114200310133002110420043430100324210)])
    (CycleCode.dead_cons dead0 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S2N1.RA1220
