/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S2N1.RA0738.Base
public import Solution.Catalog.Atoms5.S2N1.RA0738.Part16
public import Solution.Catalog.Atoms5.S2N1.RA0738.Part21
public import Solution.Catalog.Atoms5.S2N1.RA0738.Part23

/-!
# The refutation of $738_{1316}$, part 24
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S2N1.RA738

open Cslib.RelationAlgebra

/-- The lemmas of part 24. -/
def lemmas24 : List CycleCode.ChunkLemma :=
  [⟨4, 0o244000020440000330400003330, 0, 1, 2, 3, [0o00400043210, 0o10400040213, 0o10400040312,
    0o20400043210], [0, 1, 2, 3]⟩]

/-- The networks of the lemmas of part 24 are well formed and occur in no representation. -/
theorem dead24 : ∀ p ∈ lemmas24.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunk _
    (auts := auts)
    (prev :=
      [lemmas16.map (fun l => (l.n, l.code)),
       lemmas21.map (fun l => (l.n, l.code)),
       lemmas23.map (fun l => (l.n, l.code))])
    (refs :=
      [(1, 2), (2, 0), (0, 1)])
    (imports :=
      [(5, 0o113200010244000120440004330400023330), (5, 0o213300020333000140420004430300044240),
       (5, 0o333200040244000420440004330400023330)])
    (CycleCode.dead_cons dead16 <|
      CycleCode.dead_cons dead21 <|
      CycleCode.dead_cons dead23 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S2N1.RA738
