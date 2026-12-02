/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S4N0.RA1889.Base
public import Solution.Catalog.Atoms5.S4N0.RA1889.Part2
public import Solution.Catalog.Atoms5.S4N0.RA1889.Part6

/-!
# The refutation of $1889_{3013}$, part 7
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S4N0.RA1889

open Cslib.RelationAlgebra

/-- The lemmas of part 7. -/
def lemmas7 : List CycleCode.ChunkLemma :=
  [⟨5, 0o423100040231000220210003320100011110, 0, 1, 1, 4, [0o00300435120, 0o10400054312,
    0o10400053412], [0, 1, 2]⟩]

/-- The networks of the lemmas of part 7 are well formed and occur in no representation. -/
theorem dead7 : ∀ p ∈ lemmas7.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunk _
    (auts := auts)
    (prev :=
      [lemmas2.map (fun l => (l.n, l.code)),
       lemmas6.map (fun l => (l.n, l.code))])
    (refs :=
      [(1, 0), (0, 0)])
    (imports :=
      [(6, 0o433210040332100330421003340210022220100111110),
       (6, 0o111110010434200140432001340320014330200122220)])
    (CycleCode.dead_cons dead2 <|
      CycleCode.dead_cons dead6 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S4N0.RA1889
