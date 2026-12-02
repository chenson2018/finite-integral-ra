/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S2N1.RA1162.Base
public import Solution.Catalog.Atoms5.S2N1.RA1162.Part26
public import Solution.Catalog.Atoms5.S2N1.RA1162.Part80

/-!
# The refutation of $1162_{1316}$, part 81
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S2N1.RA1162

open Cslib.RelationAlgebra

/-- The lemmas of part 81. -/
def lemmas81 : List CycleCode.ChunkLemma :=
  [⟨4, 0o222000020220000220400002230, 0, 1, 4, 4, [0o00000021034, 0o00000031024, 0o10200032410],
    [0, 1, 2]⟩]

/-- The networks of the lemmas of part 81 are well formed and occur in no representation. -/
theorem dead81 : ∀ p ∈ lemmas81.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunk _
    (auts := auts)
    (prev :=
      [lemmas26.map (fun l => (l.n, l.code)),
       lemmas80.map (fun l => (l.n, l.code))])
    (refs :=
      [(1, 0), (0, 0)])
    (imports :=
      [(5, 0o222100020423000230240002220200014320), (5, 0o222200020222000220430002230400022430)])
    (CycleCode.dead_cons dead26 <|
      CycleCode.dead_cons dead80 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S2N1.RA1162
