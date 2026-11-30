/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S4N0.RA1803.Base
public import Solution.Catalog.Atoms5.S4N0.RA1803.Part1
public import Solution.Catalog.Atoms5.S4N0.RA1803.Part2

/-!
# The refutation of $1803_{3013}$, part 3
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S4N0.RA1803

open Cslib.RelationAlgebra

/-- The lemmas of part 3. -/
def lemmas3 : List CycleCode.ChunkLemma :=
  [⟨6, 0o222230020112200210142002110420022440200322220, 0, 1, 4, 4, [0o00100051062,
    0o10100002061], [0, 1, 1, 1, 1]⟩,
   ⟨6, 0o244320020112200410144004110440032440200224420, 0, 1, 4, 2, [0o00000050126,
    0o10300006120], [0, 1, 1, 1, 1]⟩,
   ⟨6, 0o212340020333200130342002330320033430100422210, 0, 1, 4, 4, [0o00100040265], [0]⟩,
   ⟨6, 0o444320040114400410144004110320034430200244220, 0, 1, 4, 2, [0o00000050136,
    0o10300006130], [0, 1, 1]⟩,
   ⟨6, 0o432210040124200310324002230230024220200124320, 0, 1, 4, 4, [0o10100003160,
    0o00100021064], [0, 1, 1]⟩]

/-- The networks of the lemmas of part 3 are well formed and occur in no representation. -/
theorem dead3 : ∀ p ∈ lemmas3.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunk _
    (auts := auts)
    (prev :=
      [lemmas1.map (fun l => (l.n, l.code)),
       lemmas2.map (fun l => (l.n, l.code))])
    (refs :=
      [(0, 2), (1, 0)])
    (imports :=
      [(5, 0o234200020244000320420004440100024210), (4, 0o224000020420000240400004240)])
    (CycleCode.dead_cons dead1 <|
      CycleCode.dead_cons dead2 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S4N0.RA1803
