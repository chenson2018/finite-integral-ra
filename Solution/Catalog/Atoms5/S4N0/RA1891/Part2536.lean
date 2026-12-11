/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S4N0.RA1891.Base
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1891
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2379
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2498
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2535

/-!
# The refutation of $1891_{3013}$, part 2536
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S4N0.RA1891

open Cslib.RelationAlgebra

/-- The lemmas of part 2536. -/
def lemmas2536 : List CycleCode.ChunkLemma :=
  [⟨7, 0o434113040133430310344204330131013410320144330103321210, 0, 1, 3, 3, [0o01456174032,
    0o10200054761, 0o20304537261, 0o31100003175, 0o40607521364], [0, 1, 2, 3, 4]⟩]

/-- The networks of the lemmas of part 2536 are well formed and occur in no representation. -/
theorem dead2536 : ∀ p ∈ lemmas2536.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunk _
    (auts := auts)
    (prev :=
      [lemmas1891.map (fun l => (l.n, l.code)),
       lemmas2379.map (fun l => (l.n, l.code)),
       lemmas2498.map (fun l => (l.n, l.code)),
       lemmas2535.map (fun l => (l.n, l.code))])
    (refs :=
      [(1, 16), (2, 0), (3, 0), (0, 5), (3, 1)])
    (imports :=
      [(8, 0o331144430124431310431441240442114340243441420124342410141413210),
       (5, 0o114400010334000130430004340100044310),
       (8, 0o231323120131434310343441330414331440123243110133344210114433310),
       (5, 0o114400010434000140430004340100044310),
       (8, 0o332113230413423340343412130311413430314143130433241140323144330)])
    (CycleCode.dead_cons dead1891 <|
      CycleCode.dead_cons dead2379 <|
      CycleCode.dead_cons dead2498 <|
      CycleCode.dead_cons dead2535 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S4N0.RA1891
