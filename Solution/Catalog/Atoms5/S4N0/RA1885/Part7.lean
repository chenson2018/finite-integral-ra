/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S4N0.RA1885.Base
public import Solution.Catalog.Atoms5.S4N0.RA1885.Part5
public import Solution.Catalog.Atoms5.S4N0.RA1885.Part6

/-!
# The refutation of $1885_{3013}$, part 7
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S4N0.RA1885

open Cslib.RelationAlgebra

/-- The lemmas of part 7. -/
def lemmas7 : List CycleCode.ChunkLemma :=
  [⟨6, 0o111210010321300130224001220420021240400134240, 0, 1, 4, 3, [0o00400060213,
    0o10200040632, 0o20100001460, 0o30300006120], [0, 0, 0, 0, 1, 1, 2, 2, 3, 3]⟩,
   ⟨6, 0o321130030212400220142001110310012430400342140, 0, 1, 4, 3, [0o00400060314,
    0o10200050643, 0o20100001560, 0o30300006130], [0, 0, 1, 2, 3]⟩,
   ⟨6, 0o243310020433100440341003330410033440100111110, 0, 1, 1, 2, [0o40000003216,
    0o30100003261], [0, 1]⟩,
   ⟨6, 0o121110010434300240131001310320014330300131230, 0, 1, 4, 4, [0o50300006340,
    0o60100004162, 0o20300006341, 0o20100003064], [0, 0, 1, 1, 2, 2, 2, 0, 0, 0, 3, 3, 3]⟩,
   ⟨6, 0o121110010434300240431001340320014330300131230, 0, 1, 4, 4, [0o20300006341,
    0o50300006340, 0o60100004162, 0o20100003064], [0, 0, 1, 1, 2, 2, 1, 1, 1, 3, 3, 3]⟩,
   ⟨6, 0o111210010434300140333001330420024340400133240, 0, 1, 4, 3, [0o20300006410,
    0o50200004603, 0o50200001632, 0o60100004362, 0o30300006120], [0, 0, 1, 1, 2, 2, 3, 3, 0, 0, 1,
    1, 4, 4, 4, 4, 4, 4]⟩,
   ⟨6, 0o321130030313400230113001110310013130400343140, 0, 1, 4, 4, [0o60300006013,
    0o60300006102], [0, 1, 1, 1, 0, 0]⟩,
   ⟨6, 0o331340030214300320113001110310034130400433140, 0, 1, 4, 4, [0o60300006013,
    0o60300006102], [0, 1, 1, 1, 0]⟩,
   ⟨6, 0o431430040313300330142001110310043430400332140, 0, 1, 4, 3, [0o30300006130,
    0o20300006510, 0o50200005604, 0o50200001643, 0o60100005463], [0, 0, 1, 2, 3, 4, 1, 2, 0, 0]⟩]

/-- The networks of the lemmas of part 7 are well formed and occur in no representation. -/
theorem dead7 : ∀ p ∈ lemmas7.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunk _
    (auts := auts)
    (prev :=
      [lemmas5.map (fun l => (l.n, l.code)),
       lemmas6.map (fun l => (l.n, l.code))])
    (refs :=
      [(0, 6), (0, 5), (1, 1), (1, 2), (0, 0), (1, 3), (1, 0)])
    (imports :=
      [(5, 0o413200040244000120420003440200024220), (5, 0o313200030442000140310003430200022120),
       (4, 0o134000010430000340400004340), (4, 0o344000030440000440200004420),
       (5, 0o111100010342000130420001440200012220), (4, 0o334000030410000340300004130),
       (4, 0o443000040430000440100003310)])
    (CycleCode.dead_cons dead5 <|
      CycleCode.dead_cons dead6 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S4N0.RA1885
