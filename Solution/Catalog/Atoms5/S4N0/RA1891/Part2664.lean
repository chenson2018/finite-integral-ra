/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S4N0.RA1891.Base
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2656
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2657
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2663

/-!
# The refutation of $1891_{3013}$, part 2664
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S4N0.RA1891

open Cslib.RelationAlgebra

/-- The lemmas of part 2664. -/
def lemmas2664 : List CycleCode.ChunkLemma :=
  [⟨5, 0o334400030134000310430004340100044310, 0, 1, 3, 3, [0o00200002510, 0o00200003501,
    0o10100103254, 0o20100103254, 0o21100231054], [0, 0, 0, 1, 1, 1, 2, 3, 4]⟩]

/-- The networks of the lemmas of part 2664 are well formed and occur in no representation. -/
theorem dead2664 : ∀ p ∈ lemmas2664.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunk _
    (auts := auts)
    (prev :=
      [lemmas2656.map (fun l => (l.n, l.code)),
       lemmas2657.map (fun l => (l.n, l.code)),
       lemmas2663.map (fun l => (l.n, l.code))])
    (refs :=
      [(0, 1), (1, 0), (2, 0)])
    (imports :=
      [(4, 0o143000010330000430100003310), (6, 0o134340010433400340143004310430033440100443310),
       (6, 0o134340010433400340143004310430033440300443330)])
    (CycleCode.dead_cons dead2656 <|
      CycleCode.dead_cons dead2657 <|
      CycleCode.dead_cons dead2663 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S4N0.RA1891
