/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S4N0.RA2627.Base
public import Solution.Catalog.Atoms5.S4N0.RA2627.Part0
public import Solution.Catalog.Atoms5.S4N0.RA2627.Part2
public import Solution.Catalog.Atoms5.S4N0.RA2627.Part5
public import Solution.Catalog.Atoms5.S4N0.RA2627.Part7

/-!
# The refutation of $2627_{3013}$, part 8
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S4N0.RA2627

open Cslib.RelationAlgebra

/-- The lemmas of part 8. -/
def lemmas8 : List CycleCode.ChunkLemma :=
  [⟨6, 0o442240040244200420412002440210024120100422110, 0, 1, 1, 1, [0o00000214356,
    0o00000305246], [0, 1]⟩,
   ⟨6, 0o412420040243400120434002440420043340100244210, 0, 1, 1, 1, [0o10100423560,
    0o20200543620, 0o31300006031, 0o40200543620, 0o50100423560, 0o60100003061], [0, 1, 2, 3, 4,
    5]⟩,
   ⟨6, 0o244130020431300440231004320310011330200331120, 0, 1, 4, 4, [0o01100325461,
    0o01100543260], [0, 1]⟩]

/-- The networks of the lemmas of part 8 are well formed and occur in no representation. -/
theorem dead8 : ∀ p ∈ lemmas8.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunk _
    (auts := auts)
    (prev :=
      [lemmas0.map (fun l => (l.n, l.code)),
       lemmas2.map (fun l => (l.n, l.code)),
       lemmas5.map (fun l => (l.n, l.code)),
       lemmas7.map (fun l => (l.n, l.code))])
    (refs :=
      [(2, 12), (0, 17), (1, 16), (3, 3), (1, 15), (0, 14), (3, 2)])
    (imports :=
      [(6, 0o244210020412100440243004120430022440400113340),
       (6, 0o424240040423200240124004210320023230100424210),
       (6, 0o414220040224400120244004220310024430200244120), (4, 0o343000030430000440100003310),
       (6, 0o413220040224400120244003220410024440200244120),
       (6, 0o424240040424200240124004210420024240100424210), (4, 0o433000040110000310100003110)])
    (CycleCode.dead_cons dead0 <|
      CycleCode.dead_cons dead2 <|
      CycleCode.dead_cons dead5 <|
      CycleCode.dead_cons dead7 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S4N0.RA2627
