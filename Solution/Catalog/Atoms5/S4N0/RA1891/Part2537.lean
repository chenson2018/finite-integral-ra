/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S4N0.RA1891.Base
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2500
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2508
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2523
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2536

/-!
# The refutation of $1891_{3013}$, part 2537
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S4N0.RA1891

open Cslib.RelationAlgebra

/-- The lemmas of part 2537. -/
def lemmas2537 : List CycleCode.ChunkLemma :=
  [⟨6, 0o311340030414400140433001140430034340100443310, 0, 1, 2, 4, [0o01005104236,
    0o11100215463, 0o21303206154, 0o30202453610], [0, 1, 2, 3]⟩]

/-- The networks of the lemmas of part 2537 are well formed and occur in no representation. -/
theorem dead2537 : ∀ p ∈ lemmas2537.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunk _
    (auts := auts)
    (prev :=
      [lemmas2500.map (fun l => (l.n, l.code)),
       lemmas2508.map (fun l => (l.n, l.code)),
       lemmas2523.map (fun l => (l.n, l.code)),
       lemmas2536.map (fun l => (l.n, l.code))])
    (refs :=
      [(3, 0), (0, 25), (2, 8), (1, 23)])
    (imports :=
      [(7, 0o434113040133430310344204330131013410320144330103321210),
       (7, 0o413324040311430130433403140431031340130243310104341310),
       (7, 0o344413030443110440213304420311043130430113140403131340),
       (7, 0o114343010341440130143404410333031430420443340103443210)])
    (CycleCode.dead_cons dead2500 <|
      CycleCode.dead_cons dead2508 <|
      CycleCode.dead_cons dead2523 <|
      CycleCode.dead_cons dead2536 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S4N0.RA1891
