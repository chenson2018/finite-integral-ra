/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S4N0.RA1889.Base
public import Solution.Catalog.Atoms5.S4N0.RA1889.Part2
public import Solution.Catalog.Atoms5.S4N0.RA1889.Part5

/-!
# The refutation of $1889_{3013}$, part 6
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S4N0.RA1889

open Cslib.RelationAlgebra

/-- The lemmas of part 6. -/
def lemmas6 : List CycleCode.ChunkLemma :=
  [⟨6, 0o433210040332100330421003340210022220100111110, 0, 1, 1, 3, [0o00400065421,
    0o10000325146, 0o10000543126], [0, 1, 2]⟩]

/-- The networks of the lemmas of part 6 are well formed and occur in no representation. -/
theorem dead6 : ∀ p ∈ lemmas6.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunk _
    (auts := auts)
    (prev :=
      [lemmas2.map (fun l => (l.n, l.code)),
       lemmas5.map (fun l => (l.n, l.code))])
    (refs :=
      [(0, 1), (1, 0)])
    (imports :=
      [(6, 0o111110010222300120432001240320012330200132220),
       (7, 0o111111010432320140323201330243012220230133420301223330)])
    (CycleCode.dead_cons dead2 <|
      CycleCode.dead_cons dead5 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S4N0.RA1889
