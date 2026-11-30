/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S4N0.RA1855.Base
public import Solution.Catalog.Atoms5.S4N0.RA1855.Part2

/-!
# The refutation of $1855_{3013}$, part 3
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S4N0.RA1855

open Cslib.RelationAlgebra

/-- The lemmas of part 3. -/
def lemmas3 : List CycleCode.ChunkLemma :=
  [⟨5, 0o324200030143000210430004440100023310, 0, 1, 4, 2, [0o00500532014, 0o10300435210], [0,
    1]⟩,
   ⟨5, 0o424200040134000210430004340100024310, 0, 1, 4, 2, [0o20400253401, 0o30500534012,
    0o40400354012, 0o50000243105, 0o60400354012, 0o70200342510, 0o100300435210, 0o110300345210,
    0o120200342510, 0o130300345210], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9]⟩,
   ⟨5, 0o441200040231000420210001320400021140, 0, 1, 1, 4, [0o140300305412], [0]⟩]

/-- The networks of the lemmas of part 3 are well formed and occur in no representation. -/
theorem dead3 : ∀ p ∈ lemmas3.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunk _
    (auts := auts)
    (prev :=
      [lemmas2.map (fun l => (l.n, l.code))])
    (refs :=
      [(0, 5), (0, 6), (0, 12), (0, 13), (0, 15), (0, 14), (0, 16), (0, 17), (0, 19), (0, 20),
       (0, 18), (0, 21), (0, 29)])
    (imports :=
      [(6, 0o444210040134300410342004330120024410400132240),
       (6, 0o342420030414300440424002140430044240100234310),
       (6, 0o112340010214200120443002140240034420100423410),
       (6, 0o224210020443100240242004420130023410400112340),
       (6, 0o244310020442100440242004420130032410400112340),
       (6, 0o214310020442100140343004430120032410400113240),
       (6, 0o344310030442100440242004420130032410400112340),
       (6, 0o412340040214200120443002140240034420100423410),
       (6, 0o422420040213400220424002140430043240100244310),
       (6, 0o421340040424200240424001240430034240100424310),
       (6, 0o413340040214200120443003140240034420100423410),
       (6, 0o431340040424200340424001240430034240100424310),
       (6, 0o134320010124100310442004240140034410200212420)])
    (CycleCode.dead_cons dead2 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S4N0.RA1855
