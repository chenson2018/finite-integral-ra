/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S4N0.RA2688.Base
public import Solution.Catalog.Atoms5.S4N0.RA2688.Part2
public import Solution.Catalog.Atoms5.S4N0.RA2688.Part3

/-!
# The refutation of $2688_{3013}$, part 4
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S4N0.RA2688

open Cslib.RelationAlgebra

/-- The lemmas of part 4. -/
def lemmas4 : List CycleCode.ChunkLemma :=
  [⟨5, 0o344100030244000420410004440200014120, 0, 1, 4, 3, [0o00300005034, 0o10300205431,
    0o20300245130], [0, 1, 2]⟩,
   ⟨5, 0o243400020441000440230003420100041310, 0, 1, 3, 4, [0o30200421530, 0o40300005310], [0,
    1]⟩]

/-- The networks of the lemmas of part 4 are well formed and occur in no representation. -/
theorem dead4 : ∀ p ∈ lemmas4.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunk _
    (auts := auts)
    (prev :=
      [lemmas2.map (fun l => (l.n, l.code)),
       lemmas3.map (fun l => (l.n, l.code))])
    (refs :=
      [(0, 1), (1, 0), (1, 1), (1, 2), (0, 0)])
    (imports :=
      [(4, 0o441000040410000440300001130), (6, 0o114240010414200140243004120340024430400423440),
       (6, 0o424210040143100210324004430420023240400114240),
       (6, 0o432240040214300320441002140230024420100431310), (4, 0o343000030410000440100003110)])
    (CycleCode.dead_cons dead2 <|
      CycleCode.dead_cons dead3 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S4N0.RA2688
