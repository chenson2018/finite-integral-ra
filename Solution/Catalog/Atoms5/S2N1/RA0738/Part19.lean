/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S2N1.RA0738.Base
public import Solution.Catalog.Atoms5.S2N1.RA0738.Part16
public import Solution.Catalog.Atoms5.S2N1.RA0738.Part18

/-!
# The refutation of $738_{1316}$, part 19
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S2N1.RA738

open Cslib.RelationAlgebra

/-- The lemmas of part 19. -/
def lemmas19 : List CycleCode.ChunkLemma :=
  [⟨4, 0o243000020430000330400004430, 0, 1, 3, 4, [0o00000030214, 0o10100003241], [0, 1]⟩]

/-- The networks of the lemmas of part 19 are well formed and occur in no representation. -/
theorem dead19 : ∀ p ∈ lemmas19.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunk _
    (auts := auts)
    (prev :=
      [lemmas16.map (fun l => (l.n, l.code)),
       lemmas18.map (fun l => (l.n, l.code))])
    (refs :=
      [(0, 0), (1, 0)])
    (imports :=
      [(5, 0o324300040433000230430003430300044440), (5, 0o443300030244000320440004330400043330)])
    (CycleCode.dead_cons dead16 <|
      CycleCode.dead_cons dead18 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S2N1.RA738
