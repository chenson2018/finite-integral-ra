/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S2N1.RA0584.Base
public import Solution.Catalog.Atoms5.S2N1.RA0584.Part1
public import Solution.Catalog.Atoms5.S2N1.RA0584.Part3
public import Solution.Catalog.Atoms5.S2N1.RA0584.Part5

/-!
# The refutation of $584_{1316}$, part 6
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S2N1.RA584

open Cslib.RelationAlgebra

/-- The lemmas of part 6. -/
def lemmas6 : List CycleCode.ChunkLemma :=
  [⟨4, 0o242000020420000330300002240, 0, 1, 1, 3, [0o00300034012, 0o10100031240], [0, 1]⟩,
   ⟨4, 0o444000030440000330400003330, 0, 1, 2, 1, [0o20000020134, 0o30300024130, 0o40300024130],
    [0, 1, 2]⟩]

/-- The networks of the lemmas of part 6 are well formed and occur in no representation. -/
theorem dead6 : ∀ p ∈ lemmas6.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunk _
    (auts := auts)
    (prev :=
      [lemmas1.map (fun l => (l.n, l.code)),
       lemmas3.map (fun l => (l.n, l.code)),
       lemmas5.map (fun l => (l.n, l.code))])
    (refs :=
      [(2, 0), (0, 0), (1, 6), (2, 5), (2, 6)])
    (imports :=
      [(5, 0o324200040134000210420003430300023240), (5, 0o424200030343000240420003330100024210),
       (5, 0o443200030332000340310004440200022120), (5, 0o243400020132000310340004440400032330),
       (5, 0o443400030132000310340004440400032330)])
    (CycleCode.dead_cons dead1 <|
      CycleCode.dead_cons dead3 <|
      CycleCode.dead_cons dead5 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S2N1.RA584
