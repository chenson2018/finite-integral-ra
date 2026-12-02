/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S2N1.RA1168.Base
public import Solution.Catalog.Atoms5.S2N1.RA1168.Part3
public import Solution.Catalog.Atoms5.S2N1.RA1168.Part20
public import Solution.Catalog.Atoms5.S2N1.RA1168.Part21

/-!
# The refutation of $1168_{1316}$, part 22
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S2N1.RA1168

open Cslib.RelationAlgebra

/-- The lemmas of part 22. -/
def lemmas22 : List CycleCode.ChunkLemma :=
  [⟨4, 0o222000020220000220400002230, 0, 1, 3, 3, [0o00000003214, 0o10100013240], [0, 1]⟩,
   ⟨4, 0o224000020420000230200003220, 0, 1, 2, 2, [0o20200021430, 0o30300034021, 0o30300024130],
    [0, 1, 2]⟩]

/-- The networks of the lemmas of part 22 are well formed and occur in no representation. -/
theorem dead22 : ∀ p ∈ lemmas22.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunk _
    (auts := auts)
    (prev :=
      [lemmas3.map (fun l => (l.n, l.code)),
       lemmas20.map (fun l => (l.n, l.code)),
       lemmas21.map (fun l => (l.n, l.code))])
    (refs :=
      [(1, 5), (2, 2), (2, 3), (0, 18)])
    (imports :=
      [(5, 0o223300020221000220210004220400041130), (5, 0o224400020222000220220003220400032230),
       (5, 0o422200030222000220220002220400022230), (5, 0o342200040222000320220002220400022230)])
    (CycleCode.dead_cons dead3 <|
      CycleCode.dead_cons dead20 <|
      CycleCode.dead_cons dead21 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S2N1.RA1168
