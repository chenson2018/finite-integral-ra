/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S2N1.RA1168.Base
public import Solution.Catalog.Atoms5.S2N1.RA1168.Part22
public import Solution.Catalog.Atoms5.S2N1.RA1168.Part25

/-!
# The refutation of $1168_{1316}$, part 26
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S2N1.RA1168

open Cslib.RelationAlgebra

/-- The lemmas of part 26. -/
def lemmas26 : List CycleCode.ChunkLemma :=
  [⟨4, 0o231000020210000420400001130, 0, 1, 2, 2, [0o00100001243, 0o10200021430, 0o00200031420],
    [0, 1, 2]⟩,
   ⟨4, 0o134000010210000420400003130, 0, 1, 2, 2, [0o20300004213, 0o30300034102, 0o40300004213,
    0o50300034012], [0, 1, 2, 3]⟩,
   ⟨4, 0o224000020310000240100003110, 0, 1, 2, 4, [0o60400041230, 0o70400041230, 0o30200013420],
    [0, 1, 2]⟩,
   ⟨4, 0o123000010420000230100004210, 0, 1, 2, 3, [0o100200001423, 0o110200012403,
    0o121300004123], [0, 1, 2]⟩,
   ⟨4, 0o442000030420000330200002220, 0, 1, 2, 2, [0o130300004021, 0o140100032041], [0, 0, 1]⟩]

/-- The networks of the lemmas of part 26 are well formed and occur in no representation. -/
theorem dead26 : ∀ p ∈ lemmas26.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunk _
    (auts := auts)
    (prev :=
      [lemmas22.map (fun l => (l.n, l.code)),
       lemmas25.map (fun l => (l.n, l.code))])
    (refs :=
      [(1, 3), (1, 6), (1, 8), (1, 10), (1, 11), (1, 12), (1, 4), (1, 9), (1, 5), (1, 13),
       (1, 16), (0, 0), (1, 19)])
    (imports :=
      [(5, 0o312100040224000120320002240100013210), (5, 0o232100020244000420320002340100013210),
       (5, 0o213300020421000130210004220400041130), (5, 0o234100020224000420420003230100013210),
       (5, 0o213300020321000140210004220400041130), (5, 0o243100020223000320310004240200014120),
       (5, 0o411200030421000130210001220400021130), (5, 0o441200030421000330210001220400021130),
       (5, 0o122400010432000230210002420100032110), (5, 0o341200040421000330210001220400021130),
       (5, 0o212300020442000130420002330100042210), (4, 0o222000020220000220400002230),
       (5, 0o423400030234000220220004420200033220)])
    (CycleCode.dead_cons dead22 <|
      CycleCode.dead_cons dead25 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S2N1.RA1168
