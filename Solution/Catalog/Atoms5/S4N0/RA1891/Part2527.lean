/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S4N0.RA1891.Base
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2522
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2526

/-!
# The refutation of $1891_{3013}$, part 2527
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S4N0.RA1891

open Cslib.RelationAlgebra

/-- The lemmas of part 2527. -/
def lemmas2527 : List CycleCode.ChunkLemma :=
  [⟨7, 0o411334040331420130414301340133031110440344340104233410, 0, 1, 2, 3, [0o01404276301,
    0o10315307264, 0o21264213750, 0o31063514207], [0, 0, 1, 2, 3]⟩]

/-- The networks of the lemmas of part 2527 are well formed and occur in no representation. -/
theorem dead2527 : ∀ p ∈ lemmas2527.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunk _
    (auts := auts)
    (prev :=
      [lemmas2522.map (fun l => (l.n, l.code)),
       lemmas2526.map (fun l => (l.n, l.code))])
    (refs :=
      [(1, 0), (1, 1), (1, 2), (0, 11)])
    (imports :=
      [(7, 0o111343010341330130312401430134031110440432340103344410),
       (8, 0o431343440321143330311141230244331120443411440313414430143433110),
       (8, 0o144133310133144410313134330443113140244313420123413410234314220),
       (8, 0o134143310443142340341244430331413430141411310333421430232441320)])
    (CycleCode.dead_cons dead2522 <|
      CycleCode.dead_cons dead2526 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S4N0.RA1891
