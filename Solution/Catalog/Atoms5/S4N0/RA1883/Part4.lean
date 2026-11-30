/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S4N0.RA1883.Base
public import Solution.Catalog.Atoms5.S4N0.RA1883.Part3

/-!
# The refutation of $1883_{3013}$, part 4
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S4N0.RA1883

open Cslib.RelationAlgebra

/-- The lemmas of part 4. -/
def lemmas4 : List CycleCode.ChunkLemma :=
  [⟨4, 0o242000020410000440200002120, 0, 1, 4, 4, [0o00300024013, 0o10100032041], [0, 1]⟩,
   ⟨4, 0o224000020420000240400004240, 0, 1, 4, 4, [0o20100031240, 0o20100020341, 0o30300004312],
    [0, 1, 2]⟩]

/-- The networks of the lemmas of part 4 are well formed and occur in no representation. -/
theorem dead4 : ∀ p ∈ lemmas4.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunk _
    (auts := auts)
    (prev :=
      [lemmas3.map (fun l => (l.n, l.code))])
    (refs :=
      [(0, 0), (0, 1), (0, 2), (0, 3)])
    (imports :=
      [(5, 0o214200020444000140220004420400024240), (5, 0o222400020134000210420002340400044240),
       (5, 0o224400020444000240220004420400044240), (5, 0o444200040444000440220004420400024240)])
    (CycleCode.dead_cons dead3 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S4N0.RA1883
