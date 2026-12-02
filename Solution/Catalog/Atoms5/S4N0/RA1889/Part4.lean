/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S4N0.RA1889.Base
public import Solution.Catalog.Atoms5.S4N0.RA1889.Part3

/-!
# The refutation of $1889_{3013}$, part 4
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S4N0.RA1889

open Cslib.RelationAlgebra

/-- The lemmas of part 4. -/
def lemmas4 : List CycleCode.ChunkLemma :=
  [⟨6, 0o433240040332300330421003340210022220100431110, 0, 1, 1, 4, [0o00504613205,
    0o10504632150, 0o20606432150, 0o30606413250, 0o40104523160, 0o40104532160], [0, 1, 2, 3, 4,
    5]⟩]

/-- The networks of the lemmas of part 4 are well formed and occur in no representation. -/
theorem dead4 : ∀ p ∈ lemmas4.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunk _
    (auts := auts)
    (prev :=
      [lemmas3.map (fun l => (l.n, l.code))])
    (refs :=
      [(0, 7), (0, 4), (0, 5), (0, 3), (0, 6)])
    (imports :=
      [(7, 0o123334010422110240221203220413032240130311110404123340),
       (7, 0o133243010224210320423103240231024220210423320403111140),
       (7, 0o222411020332430230423102340231042220210143320401311140),
       (7, 0o242221020233430420222102320431023240310242330401311140),
       (7, 0o433213040332140330422103340241022220410112440103411110)])
    (CycleCode.dead_cons dead3 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S4N0.RA1889
