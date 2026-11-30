/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S4N0.RA2650.Base
public import Solution.Catalog.Atoms5.S4N0.RA2650.Part2
public import Solution.Catalog.Atoms5.S4N0.RA2650.Part9

/-!
# The refutation of $2650_{3013}$, part 10
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S4N0.RA2650

open Cslib.RelationAlgebra

/-- The lemmas of part 10. -/
def lemmas10 : List CycleCode.ChunkLemma :=
  [⟨5, 0o224100020211000220110004110100011110, 0, 1, 4, 3, [0o00500541032, 0o10300005021], [0,
    1]⟩,
   ⟨5, 0o411100040232000120420001340100012210, 0, 1, 2, 1, [0o00100321450, 0o20000304125], [0,
    1]⟩]

/-- The networks of the lemmas of part 10 are well formed and occur in no representation. -/
theorem dead10 : ∀ p ∈ lemmas10.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunk _
    (auts := auts)
    (prev :=
      [lemmas2.map (fun l => (l.n, l.code)),
       lemmas9.map (fun l => (l.n, l.code))])
    (refs :=
      [(1, 0), (0, 1), (1, 1)])
    (imports :=
      [(6, 0o234220020412200340111004110110022110200221120), (4, 0o433000040110000310100003110),
       (6, 0o243220020112200410114003110410022140200224120)])
    (CycleCode.dead_cons dead2 <|
      CycleCode.dead_cons dead9 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S4N0.RA2650
