/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S2N1.RA0758.Base
public import Solution.Catalog.Atoms5.S2N1.RA0758.Part61
public import Solution.Catalog.Atoms5.S2N1.RA0758.Part64
public import Solution.Catalog.Atoms5.S2N1.RA0758.Part65
public import Solution.Catalog.Atoms5.S2N1.RA0758.Part68

/-!
# The refutation of $758_{1316}$, part 69
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S2N1.RA758

open Cslib.RelationAlgebra

/-- The lemmas of part 69. -/
def lemmas69 : List CycleCode.ChunkLemma :=
  [⟨4, 0o131000010240000420400001330, 0, 1, 4, 4, [0o00200020413, 0o11300004132, 0o21000030214,
    0o30200003420, 0o40000002104], [0, 1, 2, 3, 4, 4]⟩,
   ⟨4, 0o224000020320000240400003230, 0, 1, 4, 4, [0o40000003104, 0o40100002041], [0, 1]⟩,
   ⟨4, 0o311000040310000140400001130, 0, 1, 4, 4, [0o30200003410, 0o50300004321, 0o60100021043,
    0o70400042130, 0o100300014230, 0o110100023041, 0o20100002341, 0o120100021043, 0o130300004312],
    [0, 1, 2, 3, 0, 4, 5, 0, 6, 7, 8]⟩,
   ⟨4, 0o424000030320000240400003230, 0, 1, 4, 4, [0o140400041032, 0o40000003104, 0o40100002041],
    [0, 1, 2, 1]⟩]

/-- The networks of the lemmas of part 69 are well formed and occur in no representation. -/
theorem dead69 : ∀ p ∈ lemmas69.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunk _
    (auts := auts)
    (prev :=
      [lemmas61.map (fun l => (l.n, l.code)),
       lemmas64.map (fun l => (l.n, l.code)),
       lemmas65.map (fun l => (l.n, l.code)),
       lemmas68.map (fun l => (l.n, l.code))])
    (refs :=
      [(3, 1), (3, 2), (3, 3), (0, 0), (2, 0), (1, 0), (3, 4), (1, 7), (3, 5), (3, 7), (3, 6),
       (3, 8), (3, 11)])
    (imports :=
      [(5, 0o412100030431000130410002430400011130), (5, 0o341400040331000340320001440100031210),
       (5, 0o114300010443000130210003320400044130), (4, 0o111000010430000130400001430),
       (4, 0o243000020430000330400004430), (5, 0o411300030214000120310001140300043140),
       (5, 0o311400040431000130410001430400031130), (5, 0o143300010341000340140004310100041310),
       (5, 0o341400040443000330410001330100034110), (5, 0o413300030141000110430004330400041430),
       (5, 0o314400040431000130410003430400031130), (5, 0o413100030343000140130004310400014430),
       (5, 0o431100030424000430320001240400013230)])
    (CycleCode.dead_cons dead61 <|
      CycleCode.dead_cons dead64 <|
      CycleCode.dead_cons dead65 <|
      CycleCode.dead_cons dead68 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S2N1.RA758
