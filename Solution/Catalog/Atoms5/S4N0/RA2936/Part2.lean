/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S4N0.RA2936.Base
public import Solution.Catalog.Atoms5.S4N0.RA2936.Part0
public import Solution.Catalog.Atoms5.S4N0.RA2936.Part1

/-!
# The refutation of $2936_{3013}$, part 2
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S4N0.RA2936

open Cslib.RelationAlgebra

/-- The lemmas of part 2. -/
def lemmas2 : List CycleCode.ChunkLemma :=
  [⟨6, 0o432430040433400340223002320320043230400343240, 0, 1, 4, 4, [0o00000503216,
    0o10000504316, 0o20300506342], [0, 1, 2]⟩]

/-- The networks of the lemmas of part 2 are well formed and occur in no representation. -/
theorem dead2 : ∀ p ∈ lemmas2.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunk _
    (auts := auts)
    (prev :=
      [lemmas0.map (fun l => (l.n, l.code)),
       lemmas1.map (fun l => (l.n, l.code))])
    (refs :=
      [(0, 5), (0, 6), (1, 0)])
    (imports :=
      [(6, 0o332440030324400330221002220310044230400441140),
       (6, 0o343440030434400440431003340210044320400441140),
       (6, 0o343420030434200440142003310420044440300222230)])
    (CycleCode.dead_cons dead0 <|
      CycleCode.dead_cons dead1 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S4N0.RA2936
