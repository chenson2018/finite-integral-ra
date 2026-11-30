/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S4N0.RA1850.Base
public import Solution.Catalog.Atoms5.S4N0.RA1850.Part0
public import Solution.Catalog.Atoms5.S4N0.RA1850.Part6
public import Solution.Catalog.Atoms5.S4N0.RA1850.Part8

/-!
# The refutation of $1850_{3013}$, part 9
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S4N0.RA1850

open Cslib.RelationAlgebra

/-- The lemmas of part 9. -/
def lemmas9 : List CycleCode.ChunkLemma :=
  [⟨5, 0o223300020413000240210003120100033110, 0, 1, 4, 4, [0o00400253041, 0o10400153042,
    0o21500523140], [0, 1, 2]⟩]

/-- The networks of the lemmas of part 9 are well formed and occur in no representation. -/
theorem dead9 : ∀ p ∈ lemmas9.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunk _
    (auts := auts)
    (prev :=
      [lemmas0.map (fun l => (l.n, l.code)),
       lemmas6.map (fun l => (l.n, l.code)),
       lemmas8.map (fun l => (l.n, l.code))])
    (refs :=
      [(2, 16), (1, 6), (0, 15)])
    (imports :=
      [(6, 0o241220020441400440321001430310021230300241130),
       (6, 0o411320040444200140324001430310034230200224120),
       (6, 0o424140040433100240132004310210013320200412120)])
    (CycleCode.dead_cons dead0 <|
      CycleCode.dead_cons dead6 <|
      CycleCode.dead_cons dead8 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S4N0.RA1850
