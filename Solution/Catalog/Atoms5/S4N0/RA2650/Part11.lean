/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S4N0.RA2650.Base
public import Solution.Catalog.Atoms5.S4N0.RA2650.Part2
public import Solution.Catalog.Atoms5.S4N0.RA2650.Part10

/-!
# The refutation of $2650_{3013}$, part 11
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S4N0.RA2650

open Cslib.RelationAlgebra

/-- The lemmas of part 11. -/
def lemmas11 : List CycleCode.ChunkLemma :=
  [⟨4, 0o211000020110000110100001110, 0, 1, 1, 4, [0o00300004120, 0o10400043210], [0, 1]⟩,
   ⟨4, 0o241000020110000410100001110, 0, 1, 4, 3, [0o20300004312, 0o30300004021], [0, 1]⟩]

/-- The networks of the lemmas of part 11 are well formed and occur in no representation. -/
theorem dead11 : ∀ p ∈ lemmas11.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunk _
    (auts := auts)
    (prev :=
      [lemmas2.map (fun l => (l.n, l.code)),
       lemmas10.map (fun l => (l.n, l.code))])
    (refs :=
      [(0, 0), (1, 0), (1, 1), (0, 1)])
    (imports :=
      [(4, 0o411000040110000110100001110), (5, 0o224100020211000220110004110100011110),
       (5, 0o411100040232000120420001340100012210), (4, 0o433000040110000310100003110)])
    (CycleCode.dead_cons dead2 <|
      CycleCode.dead_cons dead10 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S4N0.RA2650
