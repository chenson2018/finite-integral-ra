/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S4N0.RA1846.Base
public import Solution.Catalog.Atoms5.S4N0.RA1846.Part4
public import Solution.Catalog.Atoms5.S4N0.RA1846.Part6

/-!
# The refutation of $1846_{3013}$, part 7
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S4N0.RA1846

open Cslib.RelationAlgebra

/-- The lemmas of part 7. -/
def lemmas7 : List CycleCode.ChunkLemma :=
  [⟨4, 0o111000010110000110200001120, 0, 1, 1, 4, [0o00100031240, 0o10300024103, 0o10300034102,
    0o20300034102], [0, 1, 2, 3]⟩,
   ⟨4, 0o211000020210000120100001110, 0, 1, 4, 4, [0o30300034021, 0o40100032140, 0o50100002140],
    [0, 1, 2, 2]⟩,
   ⟨4, 0o311000030210000120100001110, 0, 1, 4, 4, [0o60300034021, 0o70100012340, 0o50100002140],
    [0, 1, 2, 2]⟩]

/-- The networks of the lemmas of part 7 are well formed and occur in no representation. -/
theorem dead7 : ∀ p ∈ lemmas7.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunk _
    (auts := auts)
    (prev :=
      [lemmas4.map (fun l => (l.n, l.code)),
       lemmas6.map (fun l => (l.n, l.code))])
    (refs :=
      [(1, 0), (1, 1), (1, 2), (1, 3), (1, 4), (0, 0), (1, 5), (1, 6)])
    (imports :=
      [(5, 0o112100010142000110210002420100012110), (5, 0o211100020413000140210001120100013110),
       (5, 0o311100030413000140210001120100013110), (5, 0o312100030424000140110002210200014120),
       (5, 0o214100020221000120410004240400011140), (4, 0o241000020410000440400001140),
       (5, 0o213100020424000140110003210200014120), (5, 0o214100020321000130310004230400011140)])
    (CycleCode.dead_cons dead4 <|
      CycleCode.dead_cons dead6 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S4N0.RA1846
