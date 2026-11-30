/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S4N0.RA1852.Base
public import Solution.Catalog.Atoms5.S4N0.RA1852.Part4
public import Solution.Catalog.Atoms5.S4N0.RA1852.Part5
public import Solution.Catalog.Atoms5.S4N0.RA1852.Part7

/-!
# The refutation of $1852_{3013}$, part 8
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S4N0.RA1852

open Cslib.RelationAlgebra

/-- The lemmas of part 8. -/
def lemmas8 : List CycleCode.ChunkLemma :=
  [⟨4, 0o444000040440000440400004440, 0, 1, 1, 2, [0o00000032104, 0o10000032104, 0o10000023104,
    0o21300004132], [0, 1, 2, 3]⟩]

/-- The networks of the lemmas of part 8 are well formed and occur in no representation. -/
theorem dead8 : ∀ p ∈ lemmas8.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunk _
    (auts := auts)
    (prev :=
      [lemmas4.map (fun l => (l.n, l.code)),
       lemmas5.map (fun l => (l.n, l.code)),
       lemmas7.map (fun l => (l.n, l.code))])
    (refs :=
      [(0, 9), (2, 14), (1, 0)])
    (imports :=
      [(5, 0o444200040442000440420004440100022210), (5, 0o444400040442000440420004440100042210),
       (4, 0o344000030440000440400004440)])
    (CycleCode.dead_cons dead4 <|
      CycleCode.dead_cons dead5 <|
      CycleCode.dead_cons dead7 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S4N0.RA1852
