/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S4N0.RA1802.Base
public import Solution.Catalog.Atoms5.S4N0.RA1802.Part1

/-!
# The refutation of $1802_{3013}$, part 2
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S4N0.RA1802

open Cslib.RelationAlgebra

/-- The lemmas of part 2. -/
def lemmas2 : List CycleCode.ChunkLemma :=
  [⟨4, 0o432000040320000330200002220, 0, 1, 4, 4, [0o00100031042, 0o00100021043], [0, 1]⟩,
   ⟨4, 0o242000020420000440200002220, 0, 1, 1, 3, [0o10100031240, 0o20200032410], [0, 1]⟩,
   ⟨4, 0o432000040320000330300002230, 0, 1, 4, 4, [0o30400041032, 0o30400041023], [0, 1]⟩,
   ⟨4, 0o233000020330000330400003340, 0, 1, 1, 4, [0o40100031240, 0o50100031240], [0, 1]⟩,
   ⟨4, 0o243000020430000440300003330, 0, 1, 1, 3, [0o60100031240, 0o51000031204], [0, 1]⟩]

/-- The networks of the lemmas of part 2 are well formed and occur in no representation. -/
theorem dead2 : ∀ p ∈ lemmas2.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunk _
    (auts := auts)
    (prev :=
      [lemmas1.map (fun l => (l.n, l.code))])
    (refs :=
      [(0, 0), (0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (0, 6)])
    (imports :=
      [(5, 0o324400030243000220420004440100043210), (5, 0o423200040432000240320003330100022210),
       (5, 0o244200020442000440310004430200022120), (5, 0o444100040333000430220004320400013240),
       (5, 0o323300030344000230330003430100034310), (5, 0o324300030344000230430004440100034310),
       (5, 0o423300040433000240330003330100033310)])
    (CycleCode.dead_cons dead1 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S4N0.RA1802
