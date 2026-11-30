/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S2N1.RA1019.Base
public import Solution.Catalog.Atoms5.S2N1.RA1019.Part1
public import Solution.Catalog.Atoms5.S2N1.RA1019.Part3

/-!
# The refutation of $1019_{1316}$, part 4
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S2N1.RA1019

open Cslib.RelationAlgebra

/-- The lemmas of part 4. -/
def lemmas4 : List CycleCode.ChunkLemma :=
  [⟨4, 0o411000030410000130400001130, 0, 1, 4, 4, [0o00400040321, 0o10300024013], [0, 1]⟩,
   ⟨4, 0o441000030410000330100001110, 0, 1, 2, 1, [0o20300034021, 0o30100023140, 0o40100032140],
    [0, 1, 2]⟩,
   ⟨4, 0o443000030410000330100004110, 0, 1, 2, 1, [0o30000023104, 0o50300034021, 0o60300034120],
    [0, 1, 2]⟩,
   ⟨4, 0o143000010340000340100004310, 0, 1, 1, 2, [0o70200031420, 0o71200021430, 0o100200030421],
    [0, 1, 2]⟩]

/-- The networks of the lemmas of part 4 are well formed and occur in no representation. -/
theorem dead4 : ∀ p ∈ lemmas4.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunk _
    (auts := auts)
    (prev :=
      [lemmas1.map (fun l => (l.n, l.code)),
       lemmas3.map (fun l => (l.n, l.code))])
    (refs :=
      [(1, 0), (1, 1), (1, 2), (0, 3), (0, 0), (1, 3), (0, 2), (1, 4), (1, 5)])
    (imports :=
      [(5, 0o312400040113000110410002130400034130), (5, 0o314300040342000140310003340100042110),
       (5, 0o114400010211000120110003110400031130), (5, 0o341100040431000330110001410200011120),
       (5, 0o443100030431000330110004410200011120), (5, 0o334400040211000420110003110400031130),
       (5, 0o344300040142000310310003340100042110), (5, 0o441300030241000320110001310400041130),
       (5, 0o341400040131000310420001430300031240)])
    (CycleCode.dead_cons dead1 <|
      CycleCode.dead_cons dead3 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S2N1.RA1019
