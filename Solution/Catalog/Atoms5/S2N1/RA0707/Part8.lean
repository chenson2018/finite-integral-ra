/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S2N1.RA0707.Base
public import Solution.Catalog.Atoms5.S2N1.RA0707.Part7

/-!
# The refutation of $707_{1316}$, part 8
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S2N1.RA707

open Cslib.RelationAlgebra

/-- The lemmas of part 8. -/
def lemmas8 : List CycleCode.ChunkLemma :=
  [⟨4, 0o342000040410000330100002110, 0, 1, 3, 3, [0o00400043120, 0o10200010432], [0, 1]⟩]

/-- The networks of the lemmas of part 8 are well formed and occur in no representation. -/
theorem dead8 : ∀ p ∈ lemmas8.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunk _
    (auts := auts)
    (prev :=
      [lemmas7.map (fun l => (l.n, l.code))])
    (refs :=
      [(0, 1), (0, 2)])
    (imports :=
      [(5, 0o131400010432000430310001440100032110), (5, 0o143300010321000340430004230300041440)])
    (CycleCode.dead_cons dead7 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S2N1.RA707
