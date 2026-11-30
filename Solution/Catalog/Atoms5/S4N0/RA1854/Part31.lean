/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S4N0.RA1854.Base
public import Solution.Catalog.Atoms5.S4N0.RA1854.Part11
public import Solution.Catalog.Atoms5.S4N0.RA1854.Part30

/-!
# The refutation of $1854_{3013}$, part 31
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S4N0.RA1854

open Cslib.RelationAlgebra

/-- The lemmas of part 31. -/
def lemmas31 : List CycleCode.ChunkLemma :=
  [⟨4, 0o344000030440000440400004440, 0, 1, 1, 2, [0o00000013204, 0o10000032104], [0, 1]⟩,
   ⟨4, 0o444000040440000440200004420, 0, 1, 2, 3, [0o20400041032, 0o20400041023, 0o30300004132],
    [0, 1, 2]⟩]

/-- The networks of the lemmas of part 31 are well formed and occur in no representation. -/
theorem dead31 : ∀ p ∈ lemmas31.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunk _
    (auts := auts)
    (prev :=
      [lemmas11.map (fun l => (l.n, l.code)),
       lemmas30.map (fun l => (l.n, l.code))])
    (refs :=
      [(1, 2), (1, 3), (1, 5), (0, 0)])
    (imports :=
      [(5, 0o444200040342000430420004440100022210), (5, 0o344400030444000440420004440100044210),
       (5, 0o324100030244000220440004440400014440), (5, 0o224400020344000230440004440400044440)])
    (CycleCode.dead_cons dead11 <|
      CycleCode.dead_cons dead30 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S4N0.RA1854
