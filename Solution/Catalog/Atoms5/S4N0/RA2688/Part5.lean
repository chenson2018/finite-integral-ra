/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S4N0.RA2688.Base
public import Solution.Catalog.Atoms5.S4N0.RA2688.Part2
public import Solution.Catalog.Atoms5.S4N0.RA2688.Part4

/-!
# The refutation of $2688_{3013}$, part 5
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S4N0.RA2688

open Cslib.RelationAlgebra

/-- The lemmas of part 5. -/
def lemmas5 : List CycleCode.ChunkLemma :=
  [⟨4, 0o314000030410000140100004110, 0, 1, 2, 4, [0o00200002413, 0o10300004123], [0, 1]⟩,
   ⟨4, 0o134000010410000340200004120, 0, 1, 4, 4, [0o20100031042, 0o30200010432, 0o10100003042],
    [0, 1, 2]⟩]

/-- The networks of the lemmas of part 5 are well formed and occur in no representation. -/
theorem dead5 : ∀ p ∈ lemmas5.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunk _
    (auts := auts)
    (prev :=
      [lemmas2.map (fun l => (l.n, l.code)),
       lemmas4.map (fun l => (l.n, l.code))])
    (refs :=
      [(0, 0), (0, 1), (1, 0), (1, 1)])
    (imports :=
      [(4, 0o343000030410000440100003110), (4, 0o441000040410000440300001130),
       (5, 0o344100030244000420410004440200014120), (5, 0o243400020441000440230003420100041310)])
    (CycleCode.dead_cons dead2 <|
      CycleCode.dead_cons dead4 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S4N0.RA2688
