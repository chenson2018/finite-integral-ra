/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S4N0.RA1850.Base
public import Solution.Catalog.Atoms5.S4N0.RA1850.Part0
public import Solution.Catalog.Atoms5.S4N0.RA1850.Part3

/-!
# The refutation of $1850_{3013}$, part 5
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S4N0.RA1850

open Cslib.RelationAlgebra

/-- The lemmas of part 5. -/
def lemmas5 : List CycleCode.ChunkLemma :=
  [⟨5, 0o313300030244000120420003440200034220, 0, 1, 4, 1, [0o00100301254, 0o10200130542,
    0o20400150324, 0o30200130542, 0o40400150342, 0o50500513042], [0, 1, 2, 3, 4, 5]⟩,
   ⟨5, 0o334400030434000340430004340300044330, 0, 1, 2, 2, [0o60000304215, 0o70000314025,
    0o60000214305, 0o70000204135, 0o70000103245, 0o100000432105], [0, 1, 2, 3, 4, 5]⟩]

/-- The networks of the lemmas of part 5 are well formed and occur in no representation. -/
theorem dead5 : ∀ p ∈ lemmas5.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunk _
    (auts := auts)
    (prev :=
      [lemmas0.map (fun l => (l.n, l.code)),
       lemmas3.map (fun l => (l.n, l.code))])
    (refs :=
      [(1, 1), (1, 3), (1, 2), (1, 4), (0, 4), (0, 5), (1, 79), (0, 124), (0, 125)])
    (imports :=
      [(6, 0o442230040224300420413002240210024120100333110),
       (6, 0o421340040423200240432001240320033330100422210),
       (6, 0o124430010432100240423004340230042220100313310),
       (6, 0o421340040433200240432001340320033330100422210),
       (6, 0o124340010434200240432004340320034330100422210),
       (6, 0o124340010423400240432004240320033330100442210),
       (6, 0o434320040433200340341004330410033440200221120),
       (6, 0o334420030434200340432004340320044330100222210),
       (6, 0o334420030434200340432004340320044330200222220)])
    (CycleCode.dead_cons dead0 <|
      CycleCode.dead_cons dead3 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S4N0.RA1850
