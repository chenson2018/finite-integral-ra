/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S4N0.RA1891.Base
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2562
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2566
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2569
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2574

/-!
# The refutation of $1891_{3013}$, part 2575
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S4N0.RA1891

open Cslib.RelationAlgebra

/-- The lemmas of part 2575. -/
def lemmas2575 : List CycleCode.ChunkLemma :=
  [⟨6, 0o341130030143400410334001430430013340400344340, 0, 1, 3, 3, [0o01101053462,
    0o11502641530, 0o21606432105, 0o31100135264], [0, 1, 2, 3]⟩]

/-- The networks of the lemmas of part 2575 are well formed and occur in no representation. -/
theorem dead2575 : ∀ p ∈ lemmas2575.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunk _
    (auts := auts)
    (prev :=
      [lemmas2562.map (fun l => (l.n, l.code)),
       lemmas2566.map (fun l => (l.n, l.code)),
       lemmas2569.map (fun l => (l.n, l.code)),
       lemmas2574.map (fun l => (l.n, l.code))])
    (refs :=
      [(0, 0), (1, 3), (2, 0), (3, 0)])
    (imports :=
      [(7, 0o314443030433440140343104330114043410330443130103414310),
       (7, 0o133144010142340310441303440143012410340431430304433430),
       (7, 0o133441010134340310443303340341044430310433430401431140),
       (7, 0o334443030413440340343104130124043410330443230103414310)])
    (CycleCode.dead_cons dead2562 <|
      CycleCode.dead_cons dead2566 <|
      CycleCode.dead_cons dead2569 <|
      CycleCode.dead_cons dead2574 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S4N0.RA1891
