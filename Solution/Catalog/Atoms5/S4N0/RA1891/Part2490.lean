/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S4N0.RA1891.Base
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2296
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2437
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2468
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2489

/-!
# The refutation of $1891_{3013}$, part 2490
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S4N0.RA1891

open Cslib.RelationAlgebra

/-- The lemmas of part 2490. -/
def lemmas2490 : List CycleCode.ChunkLemma :=
  [⟨6, 0o334410030434100340134004310340044330300114430, 0, 1, 1, 2, [0o00305246310,
    0o10502643510, 0o00304356210, 0o20003254016, 0o10503652410, 0o30500635402], [0, 1, 2, 3, 4,
    5]⟩]

/-- The networks of the lemmas of part 2490 are well formed and occur in no representation. -/
theorem dead2490 : ∀ p ∈ lemmas2490.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunk _
    (auts := auts)
    (prev :=
      [lemmas2296.map (fun l => (l.n, l.code)),
       lemmas2437.map (fun l => (l.n, l.code)),
       lemmas2468.map (fun l => (l.n, l.code)),
       lemmas2489.map (fun l => (l.n, l.code))])
    (refs :=
      [(2, 0), (3, 0), (1, 23), (0, 0)])
    (imports :=
      [(7, 0o432341040311340330244102120221031420340434230301411430),
       (7, 0o131434010434210340434101340334044330410324340304114130),
       (7, 0o134432010434320340314204330142044110310334430202222120),
       (6, 0o344130030344100430314004430130014110400314340)])
    (CycleCode.dead_cons dead2296 <|
      CycleCode.dead_cons dead2437 <|
      CycleCode.dead_cons dead2468 <|
      CycleCode.dead_cons dead2489 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S4N0.RA1891
