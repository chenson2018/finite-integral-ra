/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S2N1.RA0739.Base
public import Solution.Catalog.Atoms5.S2N1.RA0739.Part42
public import Solution.Catalog.Atoms5.S2N1.RA0739.Part45

/-!
# The refutation of $739_{1316}$, part 46
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S2N1.RA739

open Cslib.RelationAlgebra

/-- The lemmas of part 46. -/
def lemmas46 : List CycleCode.ChunkLemma :=
  [⟨4, 0o124000010310000240400003130, 0, 1, 4, 4, [0o00300014302, 0o10300034012, 0o20100021043],
    [0, 1, 2]⟩,
   ⟨4, 0o444000030110000310400003130, 0, 1, 1, 3, [0o30000001234, 0o40300004031, 0o50200002410],
    [0, 1, 2, 2]⟩,
   ⟨4, 0o441000030310000340400001130, 0, 1, 4, 1, [0o50300004012, 0o60000003124, 0o70100013042],
    [0, 0, 0, 1, 2]⟩]

/-- The networks of the lemmas of part 46 are well formed and occur in no representation. -/
theorem dead46 : ∀ p ∈ lemmas46.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunk _
    (auts := auts)
    (prev :=
      [lemmas42.map (fun l => (l.n, l.code)),
       lemmas45.map (fun l => (l.n, l.code))])
    (refs :=
      [(1, 0), (1, 1), (1, 2), (1, 3), (0, 2), (0, 0), (1, 4), (1, 5)])
    (imports :=
      [(5, 0o324400040431000230410003430100031110), (5, 0o142100010344000340310002340400013130),
       (5, 0o313100040432000130430004430400012430), (5, 0o313100040134000110320004440100013210),
       (4, 0o133000010330000440400004430), (4, 0o311000040310000140400001130),
       (5, 0o131400010441000430410001330200031120), (5, 0o341400040124000310410001230200033120)])
    (CycleCode.dead_cons dead42 <|
      CycleCode.dead_cons dead45 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S2N1.RA739
