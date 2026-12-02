/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S4N0.RA2849.Base
public import Solution.Catalog.Atoms5.S4N0.RA2849.Part50
public import Solution.Catalog.Atoms5.S4N0.RA2849.Part62
public import Solution.Catalog.Atoms5.S4N0.RA2849.Part69

/-!
# The refutation of $2849_{3013}$, part 70
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S4N0.RA2849

open Cslib.RelationAlgebra

/-- The lemmas of part 70. -/
def lemmas70 : List CycleCode.ChunkLemma :=
  [⟨4, 0o332000030230000320200002320, 0, 1, 3, 4, [0o00200032410, 0o10200032401, 0o20400041023,
    0o30300004023], [0, 1, 2, 3]⟩,
   ⟨4, 0o344000030440000440300004430, 0, 1, 3, 3, [0o40000010234, 0o50300004130, 0o40000010324,
    0o60400041032, 0o50300004120], [0, 1, 2, 3, 1, 4, 4, 1]⟩,
   ⟨4, 0o233000020330000330200003320, 0, 1, 1, 4, [0o70000031204, 0o100100032140], [0, 1]⟩]

/-- The networks of the lemmas of part 70 are well formed and occur in no representation. -/
theorem dead70 : ∀ p ∈ lemmas70.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunk _
    (auts := auts)
    (prev :=
      [lemmas50.map (fun l => (l.n, l.code)),
       lemmas62.map (fun l => (l.n, l.code)),
       lemmas69.map (fun l => (l.n, l.code))])
    (refs :=
      [(2, 0), (2, 2), (2, 1), (1, 0), (2, 15), (1, 2), (0, 8), (2, 21), (2, 22)])
    (imports :=
      [(5, 0o323200030123000210430003240200023320), (5, 0o342300030132000410340002330200032420),
       (5, 0o433100040223000320320003230300013230), (4, 0o332000030320000330300002230),
       (5, 0o344300030443000440310004430200033120), (4, 0o343000030430000440400003340),
       (5, 0o332200030344000330440002440300024430), (5, 0o323200030324000230320003230100024210),
       (5, 0o234300020343000330420004440100033210)])
    (CycleCode.dead_cons dead50 <|
      CycleCode.dead_cons dead62 <|
      CycleCode.dead_cons dead69 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S4N0.RA2849
