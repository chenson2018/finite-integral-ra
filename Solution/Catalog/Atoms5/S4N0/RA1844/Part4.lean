/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S4N0.RA1844.Base
public import Solution.Catalog.Atoms5.S4N0.RA1844.Part1
public import Solution.Catalog.Atoms5.S4N0.RA1844.Part3

/-!
# The refutation of $1844_{3013}$, part 4
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S4N0.RA1844

open Cslib.RelationAlgebra

/-- The lemmas of part 4. -/
def lemmas4 : List CycleCode.ChunkLemma :=
  [⟨4, 0o432000040320000330200002220, 0, 1, 1, 3, [0o00200032410, 0o10200013420, 0o20100032140,
    0o30100032140, 0o10200012430, 0o30100023140, 0o40200031420], [0, 1, 2, 3, 4, 5, 6]⟩,
   ⟨4, 0o332000030320000330100002210, 0, 1, 3, 4, [0o50200010432, 0o60300014032], [0, 1]⟩,
   ⟨4, 0o123000010320000230300003230, 0, 1, 3, 3, [0o70000031204, 0o100100031240,
    0o100100020341], [0, 1, 2]⟩,
   ⟨4, 0o433000040330000330200003320, 0, 1, 2, 3, [0o110000032104, 0o120100032041], [0, 1]⟩]

/-- The networks of the lemmas of part 4 are well formed and occur in no representation. -/
theorem dead4 : ∀ p ∈ lemmas4.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunk _
    (auts := auts)
    (prev :=
      [lemmas1.map (fun l => (l.n, l.code)),
       lemmas3.map (fun l => (l.n, l.code))])
    (refs :=
      [(0, 1), (1, 1), (1, 2), (1, 3), (1, 4), (1, 5), (1, 6), (1, 7), (1, 8), (1, 11), (1, 12)])
    (imports :=
      [(5, 0o423200040232000220310003330200022120), (5, 0o333200030442000340210003420200022120),
       (5, 0o433200040332000330320003330100022210), (5, 0o434200040332000330320004330100022210),
       (5, 0o344200030332000430410004340200022120), (5, 0o143300010322000430110003210300032130),
       (5, 0o413300040333000130220003320300033230), (5, 0o213200020333000130220003320300023230),
       (5, 0o213300020333000130220003320300033230), (5, 0o433200040332000330230003320200022320),
       (5, 0o433300040333000330220003320300033230)])
    (CycleCode.dead_cons dead1 <|
      CycleCode.dead_cons dead3 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S4N0.RA1844
