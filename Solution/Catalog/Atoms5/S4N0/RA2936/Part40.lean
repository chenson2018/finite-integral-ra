/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S4N0.RA2936.Base
public import Solution.Catalog.Atoms5.S4N0.RA2936.Part34
public import Solution.Catalog.Atoms5.S4N0.RA2936.Part35
public import Solution.Catalog.Atoms5.S4N0.RA2936.Part39

/-!
# The refutation of $2936_{3013}$, part 40
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S4N0.RA2936

open Cslib.RelationAlgebra

/-- The lemmas of part 40. -/
def lemmas40 : List CycleCode.ChunkLemma :=
  [⟨4, 0o333000030330000330200003320, 0, 1, 1, 2, [0o00000032104, 0o10000021034, 0o20000002134,
    0o10000031024, 0o30400041032, 0o20000003124, 0o40100013240], [0, 1, 2, 3, 4, 5, 6]⟩,
   ⟨4, 0o342000030420000440300002230, 0, 1, 3, 3, [0o50400043210, 0o60400041032, 0o50400042310,
    0o70400040132, 0o100300024013, 0o60400041023, 0o100300034012, 0o110100003241], [0, 1, 2, 3, 4,
    5, 6, 7]⟩]

/-- The networks of the lemmas of part 40 are well formed and occur in no representation. -/
theorem dead40 : ∀ p ∈ lemmas40.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunk _
    (auts := auts)
    (prev :=
      [lemmas34.map (fun l => (l.n, l.code)),
       lemmas35.map (fun l => (l.n, l.code)),
       lemmas39.map (fun l => (l.n, l.code))])
    (refs :=
      [(0, 0), (2, 0), (2, 1), (2, 2), (2, 3), (2, 10), (0, 16), (0, 21), (2, 11), (1, 1)])
    (imports :=
      [(5, 0o333200030332000330220003320100022210), (5, 0o333200030232000320310003330300022130),
       (5, 0o323100030332000230320003330400012240), (5, 0o213300020233000120330003330300033330),
       (5, 0o332200030343000330430002440100023310), (5, 0o213300020342000130420003440300032230),
       (5, 0o334100030344000330220004420300014230), (5, 0o332200030322000330440002240300022430),
       (5, 0o224300020334000230320004330400034240), (4, 0o344000030440000440300004430)])
    (CycleCode.dead_cons dead34 <|
      CycleCode.dead_cons dead35 <|
      CycleCode.dead_cons dead39 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S4N0.RA2936
