/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S4N0.RA2936.Base
public import Solution.Catalog.Atoms5.S4N0.RA2936.Part0
public import Solution.Catalog.Atoms5.S4N0.RA2936.Part11
public import Solution.Catalog.Atoms5.S4N0.RA2936.Part17

/-!
# The refutation of $2936_{3013}$, part 18
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S4N0.RA2936

open Cslib.RelationAlgebra

/-- The lemmas of part 18. -/
def lemmas18 : List CycleCode.ChunkLemma :=
  [⟨5, 0o334400030344000330440004440300044430, 0, 1, 3, 3, [0o00000104325, 0o10000410325,
    0o10000310425, 0o20100104352, 0o00000104235, 0o10000410235, 0o00000103245, 0o30400154302,
    0o40000103245, 0o10000310245, 0o40000104235, 0o50200143502, 0o10000210435, 0o20100104253,
    0o10000210345, 0o40000104325, 0o50200142503, 0o20100103254, 0o50200132504, 0o60300435120], [0,
    1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19]⟩,
   ⟨5, 0o334400030344000330440004440100044410, 0, 1, 3, 4, [0o70000043215, 0o70000042315,
    0o70000032415, 0o100100432051], [0, 1, 2, 3]⟩]

/-- The networks of the lemmas of part 18 are well formed and occur in no representation. -/
theorem dead18 : ∀ p ∈ lemmas18.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunk _
    (auts := auts)
    (prev :=
      [lemmas0.map (fun l => (l.n, l.code)),
       lemmas11.map (fun l => (l.n, l.code)),
       lemmas17.map (fun l => (l.n, l.code))])
    (refs :=
      [(0, 0), (2, 0), (2, 1), (1, 0), (0, 1), (1, 1), (2, 2), (2, 5), (2, 6)])
    (imports :=
      [(6, 0o344430030444300440332004430320044330100332210),
       (6, 0o443340040344300430443003440320034430100433210),
       (6, 0o344340030443400440343004430430033440100443310),
       (6, 0o344340030223200420343004230430033440400423340),
       (6, 0o344430030444300440332004430320044330400332240),
       (6, 0o443340040344300430443003440320034430400433240),
       (6, 0o344340030443400440343004430430033440400443340),
       (6, 0o444130040334400430344004330410014440400344140),
       (6, 0o334440030344400330444004440310044430400444140)])
    (CycleCode.dead_cons dead0 <|
      CycleCode.dead_cons dead11 <|
      CycleCode.dead_cons dead17 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S4N0.RA2936
