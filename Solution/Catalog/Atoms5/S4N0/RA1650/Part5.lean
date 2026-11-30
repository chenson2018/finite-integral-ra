/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S4N0.RA1650.Base
public import Solution.Catalog.Atoms5.S4N0.RA1650.Part1
public import Solution.Catalog.Atoms5.S4N0.RA1650.Part4

/-!
# The refutation of $1650_{3013}$, part 5
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S4N0.RA1650

open Cslib.RelationAlgebra

/-- The lemmas of part 5. -/
def lemmas5 : List CycleCode.ChunkLemma :=
  [⟨4, 0o223000020320000230300003230, 0, 1, 2, 2, [0o00000012304, 0o10100001342, 0o10100010243,
    0o20300034120], [0, 1, 2, 3]⟩,
   ⟨4, 0o223000020320000230100003210, 0, 1, 2, 2, [0o30000003124, 0o40300034120, 0o40300024031,
    0o10400043210], [0, 1, 2, 3]⟩,
   ⟨4, 0o244000020440000440100004410, 0, 1, 3, 4, [0o50400041032], [0]⟩]

/-- The networks of the lemmas of part 5 are well formed and occur in no representation. -/
theorem dead5 : ∀ p ∈ lemmas5.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunk _
    (auts := auts)
    (prev :=
      [lemmas1.map (fun l => (l.n, l.code)),
       lemmas4.map (fun l => (l.n, l.code))])
    (refs :=
      [(0, 8), (1, 1), (0, 9), (1, 4), (0, 13), (1, 5)])
    (imports :=
      [(5, 0o323200030221000220310003230200021120), (5, 0o332200030223000320320002230100023210),
       (5, 0o322300030232000220330002330200032320), (5, 0o312200030221000120320002230100021210),
       (5, 0o322300030212000220310002130200032120), (5, 0o431100040144000310440001440200014420)])
    (CycleCode.dead_cons dead1 <|
      CycleCode.dead_cons dead4 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S4N0.RA1650
