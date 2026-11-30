/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S4N0.RA1855.Base
public import Solution.Catalog.Atoms5.S4N0.RA1855.Part8

/-!
# The refutation of $1855_{3013}$, part 9
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S4N0.RA1855

open Cslib.RelationAlgebra

/-- The lemmas of part 9. -/
def lemmas9 : List CycleCode.ChunkLemma :=
  [⟨4, 0o244000020210000420200004120, 0, 1, 1, 4, [0o00100021340, 0o10200032410, 0o20200001432],
    [0, 1, 2]⟩,
   ⟨4, 0o142000010420000440400002240, 0, 1, 3, 1, [0o30000003214, 0o40200032410, 0o40200023410,
    0o50000003214], [0, 1, 2, 3]⟩]

/-- The networks of the lemmas of part 9 are well formed and occur in no representation. -/
theorem dead9 : ∀ p ∈ lemmas9.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunk _
    (auts := auts)
    (prev :=
      [lemmas8.map (fun l => (l.n, l.code))])
    (refs :=
      [(0, 0), (0, 1), (0, 2), (0, 3), (0, 4), (0, 5)])
    (imports :=
      [(5, 0o222100020442000240240002420100012410), (5, 0o234400020221000320410004240200041120),
       (5, 0o214100020442000140420004440200012220), (5, 0o224300020142000210420004440100032210),
       (5, 0o134200010242000320130004410400022340), (5, 0o224300020143000210430004440100033310)])
    (CycleCode.dead_cons dead8 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S4N0.RA1855
