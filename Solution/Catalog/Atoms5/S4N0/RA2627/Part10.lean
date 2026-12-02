/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S4N0.RA2627.Base
public import Solution.Catalog.Atoms5.S4N0.RA2627.Part7
public import Solution.Catalog.Atoms5.S4N0.RA2627.Part9

/-!
# The refutation of $2627_{3013}$, part 10
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S4N0.RA2627

open Cslib.RelationAlgebra

/-- The lemmas of part 10. -/
def lemmas10 : List CycleCode.ChunkLemma :=
  [⟨6, 0o221340020244100220441001440230034420400411340, 0, 1, 3, 4, [0o00400061243,
    0o10100000562, 0o11100003260, 0o01400061243], [0, 1, 2, 2, 3]⟩,
   ⟨6, 0o344120030224100420244004220440014440300214430, 0, 1, 4, 1, [0o00400060532,
    0o01400060532, 0o10100004165, 0o21300006145], [0, 1, 2, 3]⟩]

/-- The networks of the lemmas of part 10 are well formed and occur in no representation. -/
theorem dead10 : ∀ p ∈ lemmas10.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunk _
    (auts := auts)
    (prev :=
      [lemmas7.map (fun l => (l.n, l.code)),
       lemmas9.map (fun l => (l.n, l.code))])
    (refs :=
      [(1, 0), (0, 2), (0, 3)])
    (imports :=
      [(5, 0o412200040244000120440002440200024420), (4, 0o433000040110000310100003110),
       (4, 0o343000030430000440100003310)])
    (CycleCode.dead_cons dead7 <|
      CycleCode.dead_cons dead9 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S4N0.RA2627
