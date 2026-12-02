/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S4N0.RA2627.Base
public import Solution.Catalog.Atoms5.S4N0.RA2627.Part7
public import Solution.Catalog.Atoms5.S4N0.RA2627.Part13
public import Solution.Catalog.Atoms5.S4N0.RA2627.Part17

/-!
# The refutation of $2627_{3013}$, part 18
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S4N0.RA2627

open Cslib.RelationAlgebra

/-- The lemmas of part 18. -/
def lemmas18 : List CycleCode.ChunkLemma :=
  [⟨5, 0o234100020341000330120004410300011230, 0, 1, 2, 3, [0o00400154023, 0o10500543012,
    0o10500534012, 0o20100214350], [0, 1, 2, 3]⟩,
   ⟨5, 0o224100020244000220440004440300014430, 0, 1, 4, 1, [0o30100321054, 0o41200002501], [0, 1,
    1]⟩,
   ⟨5, 0o214400020141000110330004430200041320, 0, 1, 4, 3, [0o50400451032, 0o60500520413], [0,
    1]⟩,
   ⟨5, 0o243300020344000430110003410200034120, 0, 1, 1, 4, [0o70000310245, 0o101500513420,
    0o110000310245, 0o121100000352], [0, 1, 2, 3, 3]⟩]

/-- The networks of the lemmas of part 18 are well formed and occur in no representation. -/
theorem dead18 : ∀ p ∈ lemmas18.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunk _
    (auts := auts)
    (prev :=
      [lemmas7.map (fun l => (l.n, l.code)),
       lemmas13.map (fun l => (l.n, l.code)),
       lemmas17.map (fun l => (l.n, l.code))])
    (refs :=
      [(2, 0), (2, 1), (2, 2), (2, 3), (0, 5), (2, 4), (2, 5), (2, 6), (1, 0), (2, 7), (0, 2)])
    (imports :=
      [(6, 0o343140030122100410132003210210012320300412130),
       (6, 0o412320040214300120143002110320034430100233210),
       (6, 0o133220010443300340241003420410023440200231120),
       (6, 0o244220020442200440314004430410022140200224120), (4, 0o144000010430000440100004310),
       (6, 0o244210020342100430243004420130022410100113310),
       (6, 0o241340020313100430421001140420033240400411240),
       (6, 0o443230040213400420131003110420023340100341210),
       (6, 0o414230040413200140214004120410023140300324130),
       (6, 0o443220040213400420131003110430023340200241320), (4, 0o433000040110000310100003110)])
    (CycleCode.dead_cons dead7 <|
      CycleCode.dead_cons dead13 <|
      CycleCode.dead_cons dead17 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S4N0.RA2627
