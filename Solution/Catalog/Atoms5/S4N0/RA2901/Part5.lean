/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S4N0.RA2901.Base
public import Solution.Catalog.Atoms5.S4N0.RA2901.Part1
public import Solution.Catalog.Atoms5.S4N0.RA2901.Part4

/-!
# The refutation of $2901_{3013}$, part 5
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S4N0.RA2901

open Cslib.RelationAlgebra

/-- The lemmas of part 5. -/
def lemmas5 : List CycleCode.ChunkLemma :=
  [⟨4, 0o221000020210000220100001110, 0, 1, 1, 4, [0o00400041320, 0o10100003241], [0, 1]⟩,
   ⟨4, 0o232000020320000330100002210, 0, 1, 3, 4, [0o20000030124, 0o30100030142, 0o30100020143],
    [0, 1, 2]⟩,
   ⟨4, 0o331000030310000330100001110, 0, 1, 1, 2, [0o40200032410, 0o50100003241], [0, 1]⟩]

/-- The networks of the lemmas of part 5 are well formed and occur in no representation. -/
theorem dead5 : ∀ p ∈ lemmas5.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunk _
    (auts := auts)
    (prev :=
      [lemmas1.map (fun l => (l.n, l.code)),
       lemmas4.map (fun l => (l.n, l.code))])
    (refs :=
      [(0, 0), (1, 0), (0, 11), (1, 5), (0, 1), (1, 11)])
    (imports :=
      [(5, 0o422100040221000220210002220100011110), (5, 0o111100010232000120320001330400012240),
       (5, 0o232100020123000310340002230100013410), (5, 0o234200020132000310430004340100022310),
       (5, 0o333100030331000330210003320100011110), (5, 0o111100010343000130430001440200013320)])
    (CycleCode.dead_cons dead1 <|
      CycleCode.dead_cons dead4 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S4N0.RA2901
