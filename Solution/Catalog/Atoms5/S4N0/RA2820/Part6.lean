/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S4N0.RA2820.Base
public import Solution.Catalog.Atoms5.S4N0.RA2820.Part0
public import Solution.Catalog.Atoms5.S4N0.RA2820.Part2
public import Solution.Catalog.Atoms5.S4N0.RA2820.Part5

/-!
# The refutation of $2820_{3013}$, part 6
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S4N0.RA2820

open Cslib.RelationAlgebra

/-- The lemmas of part 6. -/
def lemmas6 : List CycleCode.ChunkLemma :=
  [⟨5, 0o444300040444000440440004440200034420, 0, 1, 3, 2, [0o00000043215, 0o10100413250,
    0o20100032150], [0, 1, 2]⟩]

/-- The networks of the lemmas of part 6 are well formed and occur in no representation. -/
theorem dead6 : ∀ p ∈ lemmas6.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunk _
    (auts := auts)
    (prev :=
      [lemmas0.map (fun l => (l.n, l.code)),
       lemmas2.map (fun l => (l.n, l.code)),
       lemmas5.map (fun l => (l.n, l.code))])
    (refs :=
      [(0, 1), (2, 2), (1, 0)])
    (imports :=
      [(5, 0o444100040441000440410004440200011120),
       (6, 0o444330040442200440414004440140032110300324430),
       (5, 0o444400040444000440220004420300044230)])
    (CycleCode.dead_cons dead0 <|
      CycleCode.dead_cons dead2 <|
      CycleCode.dead_cons dead5 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S4N0.RA2820
