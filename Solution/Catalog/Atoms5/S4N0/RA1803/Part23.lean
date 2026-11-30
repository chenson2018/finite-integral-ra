/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S4N0.RA1803.Base
public import Solution.Catalog.Atoms5.S4N0.RA1803.Part2
public import Solution.Catalog.Atoms5.S4N0.RA1803.Part5
public import Solution.Catalog.Atoms5.S4N0.RA1803.Part22

/-!
# The refutation of $1803_{3013}$, part 23
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S4N0.RA1803

open Cslib.RelationAlgebra

/-- The lemmas of part 23. -/
def lemmas23 : List CycleCode.ChunkLemma :=
  [⟨5, 0o441100040244000420440001440100014410, 0, 1, 2, 4, [0o00200432510, 0o10100342150,
    0o00200423510, 0o10100243150, 0o20000000325], [0, 1, 2, 3, 4, 4]⟩,
   ⟨5, 0o443100040134000410340003330300014430, 0, 1, 4, 4, [0o30400150432, 0o40000324015,
    0o51100002150], [0, 1, 2, 2]⟩]

/-- The networks of the lemmas of part 23 are well formed and occur in no representation. -/
theorem dead23 : ∀ p ∈ lemmas23.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunk _
    (auts := auts)
    (prev :=
      [lemmas2.map (fun l => (l.n, l.code)),
       lemmas5.map (fun l => (l.n, l.code)),
       lemmas22.map (fun l => (l.n, l.code))])
    (refs :=
      [(2, 1), (2, 2), (1, 5), (2, 3), (2, 4), (0, 0)])
    (imports :=
      [(6, 0o442110040224400420144002210420014440100144210),
       (6, 0o424240040414100240414004140410024140200414120), (4, 0o442000040220000420200002220),
       (6, 0o433330040431100340144003310440031440100314410),
       (6, 0o144310010443100440134004410340033330400114440), (4, 0o224000020420000240400004240)])
    (CycleCode.dead_cons dead2 <|
      CycleCode.dead_cons dead5 <|
      CycleCode.dead_cons dead22 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S4N0.RA1803
