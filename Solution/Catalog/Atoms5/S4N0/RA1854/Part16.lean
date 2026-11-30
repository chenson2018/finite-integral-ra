/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S4N0.RA1854.Base
public import Solution.Catalog.Atoms5.S4N0.RA1854.Part14
public import Solution.Catalog.Atoms5.S4N0.RA1854.Part15

/-!
# The refutation of $1854_{3013}$, part 16
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S4N0.RA1854

open Cslib.RelationAlgebra

/-- The lemmas of part 16. -/
def lemmas16 : List CycleCode.ChunkLemma :=
  [⟨5, 0o311100030412000140320001130200012220, 0, 1, 3, 3, [0o00100321054, 0o10100321054,
    0o20100321054, 0o30100321054, 0o40100321054, 0o50100321054, 0o60100321054, 0o70100321054,
    0o100100321054, 0o110100321054, 0o120100321054, 0o130100321054], [0, 1, 2, 3, 4, 5, 6, 7, 8,
    9, 10, 11]⟩]

/-- The networks of the lemmas of part 16 are well formed and occur in no representation. -/
theorem dead16 : ∀ p ∈ lemmas16.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunk _
    (auts := auts)
    (prev :=
      [lemmas14.map (fun l => (l.n, l.code)),
       lemmas15.map (fun l => (l.n, l.code))])
    (refs :=
      [(1, 7), (1, 10), (1, 13), (1, 8), (1, 11), (0, 4), (0, 5), (0, 6), (0, 7), (1, 9), (1, 12),
       (1, 14)])
    (imports :=
      [(6, 0o412230040321100130231002220310021330100311110),
       (6, 0o412230040321100130231002220310021330200311120),
       (6, 0o412230040321100130231002220310021330300311130),
       (6, 0o412330040321100130231002220310031330100311110),
       (6, 0o412330040321100130231002220310031330200311120),
       (6, 0o412130040322100130231002220310012330100311110),
       (6, 0o412130040322100130231002220310012330200311120),
       (6, 0o412130040322100130231002220310012330300311130),
       (6, 0o412130040322100130231002220310012330400311140),
       (6, 0o412230040322100130231002220310022330100311110),
       (6, 0o412230040322100130231002220310022330200311120),
       (6, 0o412230040322100130231002220310022330300311130)])
    (CycleCode.dead_cons dead14 <|
      CycleCode.dead_cons dead15 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S4N0.RA1854
