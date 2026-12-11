/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S4N0.RA1891.Base
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2522
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2526
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2527

/-!
# The refutation of $1891_{3013}$, part 2528
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S4N0.RA1891

open Cslib.RelationAlgebra

/-- The lemmas of part 2528. -/
def lemmas2528 : List CycleCode.ChunkLemma :=
  [⟨7, 0o233124020113440310413403140133013110430243340104443310, 0, 1, 3, 2, [0o01404572310,
    0o11504725301, 0o20336457201], [0, 0, 1, 1, 2]⟩]

/-- The networks of the lemmas of part 2528 are well formed and occur in no representation. -/
theorem dead2528 : ∀ p ∈ lemmas2528.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunk _
    (auts := auts)
    (prev :=
      [lemmas2522.map (fun l => (l.n, l.code)),
       lemmas2526.map (fun l => (l.n, l.code)),
       lemmas2527.map (fun l => (l.n, l.code))])
    (refs :=
      [(1, 0), (2, 0), (0, 5)])
    (imports :=
      [(7, 0o111343010341330130312401430134031110440432340103344410),
       (7, 0o411334040331420130414301340133031110440344340104233410),
       (8, 0o341213330321142430111431210434421140432111340343444330132342410)])
    (CycleCode.dead_cons dead2522 <|
      CycleCode.dead_cons dead2526 <|
      CycleCode.dead_cons dead2527 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S4N0.RA1891
