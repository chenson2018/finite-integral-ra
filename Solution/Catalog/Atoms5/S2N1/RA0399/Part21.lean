/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S2N1.RA0399.Base
public import Solution.Catalog.Atoms5.S2N1.RA0399.Part17
public import Solution.Catalog.Atoms5.S2N1.RA0399.Part20

/-!
# The refutation of $399_{1316}$, part 21
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S2N1.RA399

open Cslib.RelationAlgebra

/-- The lemmas of part 21. -/
def lemmas21 : List CycleCode.ChunkLemma :=
  [⟨4, 0o121000010220000220100001210, 0, 1, 3, 2, [0o00400042013, 0o10100032041, 0o20400042310,
    0o30400042013, 0o40400042310, 0o50100002341], [0, 1, 2, 3, 4, 5]⟩,
   ⟨4, 0o132000010210000420200002120, 0, 1, 1, 1, [0o61100030241, 0o70200030421, 0o100100013042],
    [0, 1, 2]⟩]

/-- The networks of the lemmas of part 21 are well formed and occur in no representation. -/
theorem dead21 : ∀ p ∈ lemmas21.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunk _
    (auts := auts)
    (prev :=
      [lemmas17.map (fun l => (l.n, l.code)),
       lemmas20.map (fun l => (l.n, l.code))])
    (refs :=
      [(1, 0), (1, 1), (1, 3), (0, 0), (1, 2), (1, 4), (0, 1), (1, 5), (1, 6)])
    (imports :=
      [(5, 0o442100030221000320110002210200011120), (5, 0o113200010232000120310004440200022120),
       (5, 0o432400030122000410210002220100032110), (5, 0o342100040221000320110002210200011120),
       (5, 0o342400040122000310210002220100032110), (5, 0o213100020142000110420004330200012220),
       (5, 0o122400010221000220110002210200031120), (5, 0o211300020112000110310001140200042120),
       (5, 0o421200030241000220110001310300021140)])
    (CycleCode.dead_cons dead17 <|
      CycleCode.dead_cons dead20 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S2N1.RA399
