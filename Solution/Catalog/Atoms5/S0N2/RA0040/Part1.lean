/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S0N2.RA0040.Base
public import Solution.Catalog.Atoms5.S0N2.RA0040.Part0

/-!
# The refutation of $40_{83}$, part 1
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S0N2.RA40

open Cslib.RelationAlgebra

/-- The lemmas of part 1. -/
def lemmas1 : List CycleCode.ChunkLemma :=
  [⟨5, 0o112100020123000220310001140400024230, 0, 1, 1, 1, [0o00100302451, 0o10500503412], [0,
    1]⟩,
   ⟨5, 0o121200020213000110320002240300014140, 0, 1, 2, 2, [0o20400154203, 0o30100213450], [0,
    1]⟩]

/-- The networks of the lemmas of part 1 are well formed and occur in no representation. -/
theorem dead1 : ∀ p ∈ lemmas1.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunk _
    (auts := auts)
    (prev :=
      [lemmas0.map (fun l => (l.n, l.code))])
    (refs :=
      [(0, 0), (0, 1), (0, 2), (0, 3)])
    (imports :=
      [(6, 0o312420040221300210213001110320032240100144120),
       (6, 0o214130010423200230221003110210024110400412230),
       (6, 0o124320020411300130221003210210042110400142230),
       (6, 0o311420040221300210213002110320032240100144120)])
    (CycleCode.dead_cons dead0 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S0N2.RA40
