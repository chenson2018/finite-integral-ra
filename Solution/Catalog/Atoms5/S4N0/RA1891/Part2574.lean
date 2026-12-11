/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S4N0.RA1891.Base
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2186
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2560
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2571
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2572
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2573

/-!
# The refutation of $1891_{3013}$, part 2574
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S4N0.RA1891

open Cslib.RelationAlgebra

/-- The lemmas of part 2574. -/
def lemmas2574 : List CycleCode.ChunkLemma :=
  [⟨7, 0o334443030413440340343104130124043410330443230103414310, 0, 1, 2, 3, [0o00405671432,
    0o11063250147, 0o20002154367, 0o31025413067, 0o40103521476, 0o51135420176], [0, 1, 2, 3, 4,
    5]⟩]

/-- The networks of the lemmas of part 2574 are well formed and occur in no representation. -/
theorem dead2574 : ∀ p ∈ lemmas2574.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunk _
    (auts := auts)
    (prev :=
      [lemmas2186.map (fun l => (l.n, l.code)),
       lemmas2560.map (fun l => (l.n, l.code)),
       lemmas2571.map (fun l => (l.n, l.code)),
       lemmas2572.map (fun l => (l.n, l.code)),
       lemmas2573.map (fun l => (l.n, l.code))])
    (refs :=
      [(2, 0), (0, 6), (4, 1), (1, 25), (3, 2), (4, 2)])
    (imports :=
      [(8, 0o432114340314413330143442110312114430323143130344142230133413410),
       (8, 0o334434130113242310444314140333343430112324310444433140112132410),
       (8, 0o314143230334141130432434340413114340332412130423443340121312210),
       (8, 0o434143140331343330441424340213411420332431130423443340113242210),
       (8, 0o443112340112324410344133130342412430334134430132212310134344310),
       (8, 0o141322310343314430314241430442333140124234410432122240134434310)])
    (CycleCode.dead_cons dead2186 <|
      CycleCode.dead_cons dead2560 <|
      CycleCode.dead_cons dead2571 <|
      CycleCode.dead_cons dead2572 <|
      CycleCode.dead_cons dead2573 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S4N0.RA1891
