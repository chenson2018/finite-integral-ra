/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S2N1.RA0739.Base
public import Solution.Catalog.Atoms5.S2N1.RA0739.Part37
public import Solution.Catalog.Atoms5.S2N1.RA0739.Part41

/-!
# The refutation of $739_{1316}$, part 42
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S2N1.RA739

open Cslib.RelationAlgebra

/-- The lemmas of part 42. -/
def lemmas42 : List CycleCode.ChunkLemma :=
  [⟨4, 0o311000040310000140400001130, 0, 1, 4, 4, [0o00200021403, 0o10300024103, 0o20300024013,
    0o30400043012], [0, 1, 2, 3]⟩,
   ⟨4, 0o132000010320000440400002230, 0, 1, 4, 4, [0o40400043210, 0o40400042310], [0, 1]⟩,
   ⟨4, 0o133000010330000440400004430, 0, 1, 1, 4, [0o50300014302, 0o50300014203], [0, 1]⟩]

/-- The networks of the lemmas of part 42 are well formed and occur in no representation. -/
theorem dead42 : ∀ p ∈ lemmas42.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunk _
    (auts := auts)
    (prev :=
      [lemmas37.map (fun l => (l.n, l.code)),
       lemmas41.map (fun l => (l.n, l.code))])
    (refs :=
      [(1, 2), (1, 4), (1, 3), (0, 1), (1, 5), (1, 6)])
    (imports :=
      [(5, 0o311400040341000140310001340100031110), (5, 0o131400010432000430410001430100032110),
       (5, 0o313400040341000140310004340100031110), (5, 0o434400030113000410310003140400034130),
       (5, 0o314300040132000110320003440400042230), (5, 0o344400040311000340310003140400031130)])
    (CycleCode.dead_cons dead37 <|
      CycleCode.dead_cons dead41 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S2N1.RA739
