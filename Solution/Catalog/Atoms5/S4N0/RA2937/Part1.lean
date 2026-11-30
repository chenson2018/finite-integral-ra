/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S4N0.RA2937.Base
public import Solution.Catalog.Atoms5.S4N0.RA2937.Part0

/-!
# The refutation of $2937_{3013}$, part 1
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S4N0.RA2937

open Cslib.RelationAlgebra

/-- The lemmas of part 1. -/
def lemmas1 : List CycleCode.ChunkLemma :=
  [⟨5, 0o344300030443000440410004440400033140, 0, 1, 1, 3, [0o00000430215, 0o10000430215], [0,
    1]⟩,
   ⟨5, 0o344400030444000440330004430100044310, 0, 1, 3, 4, [0o20400251043, 0o20400251034,
    0o30400251043], [0, 1, 2]⟩,
   ⟨5, 0o414300040441000140430004440400031340, 0, 1, 1, 3, [0o40000034215, 0o50000034215], [0,
    1]⟩,
   ⟨5, 0o144400010444000440330004430100044310, 0, 1, 3, 4, [0o60400251043, 0o60400251034,
    0o70400251043], [0, 1, 2]⟩]

/-- The networks of the lemmas of part 1 are well formed and occur in no representation. -/
theorem dead1 : ∀ p ∈ lemmas1.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunk _
    (auts := auts)
    (prev :=
      [lemmas0.map (fun l => (l.n, l.code))])
    (refs :=
      [(0, 0), (0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (0, 13), (0, 14)])
    (imports :=
      [(6, 0o334420030344200330141004410420044440300221230),
       (6, 0o334440030344400330141004410440044440300441430),
       (6, 0o133440010434100340144003310440044440300414430),
       (6, 0o133440010434400340144003310440044440300444430),
       (6, 0o133410010444200340142003410420044440300122230),
       (6, 0o133410010444400340144003410440044440300144430),
       (6, 0o133440010434100340144003310440044440100414410),
       (6, 0o133440010434400340144003310440044440100444410)])
    (CycleCode.dead_cons dead0 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S4N0.RA2937
