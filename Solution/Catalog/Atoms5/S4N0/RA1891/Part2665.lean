/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S4N0.RA1891.Base
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2656
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2657
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2664

/-!
# The refutation of $1891_{3013}$, part 2665
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S4N0.RA1891

open Cslib.RelationAlgebra

/-- The lemmas of part 2665. -/
def lemmas2665 : List CycleCode.ChunkLemma :=
  [⟨4, 0o344000030430000440100004310, 0, 1, 4, 3, [0o01300004310, 0o10300034210, 0o21300024310],
    [0, 1, 0, 0, 2]⟩]

/-- The networks of the lemmas of part 2665 are well formed and occur in no representation. -/
theorem dead2665 : ∀ p ∈ lemmas2665.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunk _
    (auts := auts)
    (prev :=
      [lemmas2656.map (fun l => (l.n, l.code)),
       lemmas2657.map (fun l => (l.n, l.code)),
       lemmas2664.map (fun l => (l.n, l.code))])
    (refs :=
      [(0, 1), (2, 0), (1, 5)])
    (imports :=
      [(4, 0o143000010330000430100003310), (5, 0o334400030134000310430004340100044310),
       (5, 0o343400030443000440330003430100043310)])
    (CycleCode.dead_cons dead2656 <|
      CycleCode.dead_cons dead2657 <|
      CycleCode.dead_cons dead2664 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S4N0.RA1891
