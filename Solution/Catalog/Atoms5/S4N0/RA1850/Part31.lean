/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S4N0.RA1850.Base
public import Solution.Catalog.Atoms5.S4N0.RA1850.Part24
public import Solution.Catalog.Atoms5.S4N0.RA1850.Part28
public import Solution.Catalog.Atoms5.S4N0.RA1850.Part30

/-!
# The refutation of $1850_{3013}$, part 31
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S4N0.RA1850

open Cslib.RelationAlgebra

/-- The lemmas of part 31. -/
def lemmas31 : List CycleCode.ChunkLemma :=
  [⟨5, 0o421200040132000210310001330100022110, 0, 1, 4, 4, [0o00300145032, 0o10100143052,
    0o20400154302], [0, 1, 2]⟩]

/-- The networks of the lemmas of part 31 are well formed and occur in no representation. -/
theorem dead31 : ∀ p ∈ lemmas31.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunk _
    (auts := auts)
    (prev :=
      [lemmas24.map (fun l => (l.n, l.code)),
       lemmas28.map (fun l => (l.n, l.code)),
       lemmas30.map (fun l => (l.n, l.code))])
    (refs :=
      [(0, 5), (2, 0), (1, 0)])
    (imports :=
      [(6, 0o141330010224200420413001240210034120100323110),
       (6, 0o131430010422200340241001220410042440300321130),
       (6, 0o413130040244400120422003440210014220100342110)])
    (CycleCode.dead_cons dead24 <|
      CycleCode.dead_cons dead28 <|
      CycleCode.dead_cons dead30 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S4N0.RA1850
