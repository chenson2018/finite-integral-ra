/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S4N0.RA1885.Base
public import Solution.Catalog.Atoms5.S4N0.RA1885.Part3
public import Solution.Catalog.Atoms5.S4N0.RA1885.Part5
public import Solution.Catalog.Atoms5.S4N0.RA1885.Part6
public import Solution.Catalog.Atoms5.S4N0.RA1885.Part7

/-!
# The refutation of $1885_{3013}$, part 8
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S4N0.RA1885

open Cslib.RelationAlgebra

/-- The lemmas of part 8. -/
def lemmas8 : List CycleCode.ChunkLemma :=
  [⟨5, 0o111100010342000130320001430200012220, 0, 1, 4, 4, [0o00100423051, 0o10100230451,
    0o20100003152, 0o30100021054, 0o40100021054, 0o50100021054], [0, 1, 2, 2, 3, 4, 5]⟩,
   ⟨5, 0o111100010233000120330001330400013340, 0, 1, 3, 4, [0o60300415302, 0o70100302451,
    0o100300415302, 0o110100032451, 0o100300415203, 0o110100023451, 0o120300325014,
    0o130100410352, 0o140100103452], [0, 1, 2, 3, 4, 5, 6, 7, 8]⟩,
   ⟨5, 0o324100030341000230410004440100011110, 0, 1, 1, 2, [0o150000003215, 0o160100003251], [0,
    1]⟩]

/-- The networks of the lemmas of part 8 are well formed and occur in no representation. -/
theorem dead8 : ∀ p ∈ lemmas8.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunk _
    (auts := auts)
    (prev :=
      [lemmas3.map (fun l => (l.n, l.code)),
       lemmas5.map (fun l => (l.n, l.code)),
       lemmas6.map (fun l => (l.n, l.code)),
       lemmas7.map (fun l => (l.n, l.code))])
    (refs :=
      [(3, 0), (3, 1), (2, 0), (1, 1), (0, 0), (1, 2), (3, 3), (3, 6), (3, 4), (3, 7), (3, 2),
       (3, 5), (3, 8), (1, 0), (2, 2)])
    (imports :=
      [(6, 0o111210010321300130224001220420021240400134240),
       (6, 0o321130030212400220142001110310012430400342140), (4, 0o443000040430000440100003310),
       (5, 0o324100030241000220410004440100011110), (5, 0o324100030241000220410004440200011120),
       (5, 0o324100030241000220410004440300011130),
       (6, 0o121110010434300240131001310320014330300131230),
       (6, 0o321130030313400230113001110310013130400343140),
       (6, 0o121110010434300240431001340320014330300131230),
       (6, 0o331340030214300320113001110310034130400433140),
       (6, 0o243310020433100440341003330410033440100111110),
       (6, 0o111210010434300140333001330420024340400133240),
       (6, 0o431430040313300330142001110310043430400332140),
       (5, 0o111100010342000130420001440200012220), (4, 0o344000030440000440200004420)])
    (CycleCode.dead_cons dead3 <|
      CycleCode.dead_cons dead5 <|
      CycleCode.dead_cons dead6 <|
      CycleCode.dead_cons dead7 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S4N0.RA1885
