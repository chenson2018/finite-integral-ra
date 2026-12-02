/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S2N1.RA0584.Base
public import Solution.Catalog.Atoms5.S2N1.RA0584.Part6
public import Solution.Catalog.Atoms5.S2N1.RA0584.Part9
public import Solution.Catalog.Atoms5.S2N1.RA0584.Part11

/-!
# The refutation of $584_{1316}$, part 12
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S2N1.RA584

open Cslib.RelationAlgebra

/-- The lemmas of part 12. -/
def lemmas12 : List CycleCode.ChunkLemma :=
  [⟨4, 0o232000020320000440200002220, 0, 1, 1, 4, [0o01000003214, 0o10000032014], [0, 1]⟩,
   ⟨4, 0o442000030420000330200002220, 0, 1, 4, 3, [0o21100001340, 0o21100001240, 0o30000003214],
    [0, 1, 2]⟩]

/-- The networks of the lemmas of part 12 are well formed and occur in no representation. -/
theorem dead12 : ∀ p ∈ lemmas12.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunk _
    (auts := auts)
    (prev :=
      [lemmas6.map (fun l => (l.n, l.code)),
       lemmas9.map (fun l => (l.n, l.code)),
       lemmas11.map (fun l => (l.n, l.code))])
    (refs :=
      [(1, 2), (2, 0), (1, 3), (0, 1)])
    (imports :=
      [(4, 0o244000020440000330400003330), (5, 0o223400020234000220210004420300033140),
       (4, 0o432000030320000440400002230), (4, 0o444000030440000330400003330)])
    (CycleCode.dead_cons dead6 <|
      CycleCode.dead_cons dead9 <|
      CycleCode.dead_cons dead11 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S2N1.RA584
