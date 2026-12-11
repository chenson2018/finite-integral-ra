/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S4N0.RA1891.Base
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2656
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2665

/-!
# The refutation of $1891_{3013}$, part 2666
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S4N0.RA1891

open Cslib.RelationAlgebra

/-- The lemmas of part 2666. -/
def lemmas2666 : List CycleCode.ChunkLemma :=
  [⟨3, 0o440000040100000410, 0, 1, 3, 4, [0o01300003201, 0o10200002310], [0, 1]⟩]

/-- The networks of the lemmas of part 2666 are well formed and occur in no representation. -/
theorem dead2666 : ∀ p ∈ lemmas2666.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunk _
    (auts := auts)
    (prev :=
      [lemmas2656.map (fun l => (l.n, l.code)),
       lemmas2665.map (fun l => (l.n, l.code))])
    (refs :=
      [(0, 1), (1, 0)])
    (imports :=
      [(4, 0o143000010330000430100003310), (4, 0o344000030430000440100004310)])
    (CycleCode.dead_cons dead2656 <|
      CycleCode.dead_cons dead2665 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S4N0.RA1891
