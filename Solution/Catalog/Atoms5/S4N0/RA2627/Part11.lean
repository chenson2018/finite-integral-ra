/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S4N0.RA2627.Base
public import Solution.Catalog.Atoms5.S4N0.RA2627.Part4
public import Solution.Catalog.Atoms5.S4N0.RA2627.Part9
public import Solution.Catalog.Atoms5.S4N0.RA2627.Part10

/-!
# The refutation of $2627_{3013}$, part 11
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S4N0.RA2627

open Cslib.RelationAlgebra

/-- The lemmas of part 11. -/
def lemmas11 : List CycleCode.ChunkLemma :=
  [⟨5, 0o242400020424000440320002230100044210, 0, 1, 3, 4, [0o00100214350, 0o10000143025], [0,
    1]⟩,
   ⟨5, 0o443200040244000420440003440100024410, 0, 1, 3, 4, [0o20100004152, 0o00400053214,
    0o31400054032], [0, 1, 2]⟩]

/-- The networks of the lemmas of part 11 are well formed and occur in no representation. -/
theorem dead11 : ∀ p ∈ lemmas11.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunk _
    (auts := auts)
    (prev :=
      [lemmas4.map (fun l => (l.n, l.code)),
       lemmas9.map (fun l => (l.n, l.code)),
       lemmas10.map (fun l => (l.n, l.code))])
    (refs :=
      [(2, 1), (2, 0), (0, 1), (1, 0)])
    (imports :=
      [(6, 0o344120030224100420244004220440014440300214430),
       (6, 0o221340020244100220441001440230034420400411340), (4, 0o344000030440000440100004410),
       (5, 0o412200040244000120440002440200024420)])
    (CycleCode.dead_cons dead4 <|
      CycleCode.dead_cons dead9 <|
      CycleCode.dead_cons dead10 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S4N0.RA2627
