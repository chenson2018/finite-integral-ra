/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S4N0.RA1883.Base
public import Solution.Catalog.Atoms5.S4N0.RA1883.Part1
public import Solution.Catalog.Atoms5.S4N0.RA1883.Part2

/-!
# The refutation of $1883_{3013}$, part 3
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S4N0.RA1883

open Cslib.RelationAlgebra

/-- The lemmas of part 3. -/
def lemmas3 : List CycleCode.ChunkLemma :=
  [⟨5, 0o214200020444000140220004420400024240, 0, 1, 4, 3, [0o00300015234, 0o10100043251], [0,
    1]⟩,
   ⟨5, 0o222400020134000210420002340400044240, 0, 1, 4, 4, [0o20100031450, 0o30100430251], [0,
    1]⟩,
   ⟨5, 0o224400020444000240220004420400044240, 0, 1, 3, 4, [0o40500521034, 0o50300435210], [0,
    1]⟩,
   ⟨5, 0o444200040444000440220004420400024240, 0, 1, 3, 4, [0o60500523140, 0o20400050431], [0,
    1]⟩]

/-- The networks of the lemmas of part 3 are well formed and occur in no representation. -/
theorem dead3 : ∀ p ∈ lemmas3.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunk _
    (auts := auts)
    (prev :=
      [lemmas1.map (fun l => (l.n, l.code)),
       lemmas2.map (fun l => (l.n, l.code))])
    (refs :=
      [(1, 0), (1, 1), (0, 1), (1, 2), (1, 3), (1, 4), (1, 5)])
    (imports :=
      [(6, 0o442420040324400430241002220410044440200241120),
       (6, 0o242440020214400420444002140220044420300444230),
       (5, 0o324400030244000220440004440400044440),
       (6, 0o242220020413300440244002120440023440400234440),
       (6, 0o143330010224200420444003240440034440200324420),
       (6, 0o242440020444400440243002420220044420400443240),
       (6, 0o134330010424200340444004240440034440200324420)])
    (CycleCode.dead_cons dead1 <|
      CycleCode.dead_cons dead2 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S4N0.RA1883
