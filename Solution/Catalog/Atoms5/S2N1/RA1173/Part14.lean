/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S2N1.RA1173.Base
public import Solution.Catalog.Atoms5.S2N1.RA1173.Part1
public import Solution.Catalog.Atoms5.S2N1.RA1173.Part2
public import Solution.Catalog.Atoms5.S2N1.RA1173.Part4
public import Solution.Catalog.Atoms5.S2N1.RA1173.Part9

/-!
# The refutation of $1173_{1316}$, part 14
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S2N1.RA1173

open Cslib.RelationAlgebra

/-- The lemmas of part 14. -/
def lemmas14 : List CycleCode.ChunkLemma :=
  [⟨7, 0o113314010321440140243304220322041340220134220403342230, 0, 1, 4, 2, [0o00000064307,
    0o10300357124, 0o20303107642, 0o01400075306, 0o30500765342], [0, 1, 0, 2, 3, 4]⟩,
   ⟨7, 0o234112020211130420114203110231011120230113420402421430, 0, 1, 2, 2, [0o40103615074],
    [0]⟩]

/-- The networks of the lemmas of part 14 are well formed and occur in no representation. -/
theorem dead14 : ∀ p ∈ lemmas14.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunk _
    (auts := auts)
    (prev :=
      [lemmas1.map (fun l => (l.n, l.code)),
       lemmas2.map (fun l => (l.n, l.code)),
       lemmas4.map (fun l => (l.n, l.code)),
       lemmas9.map (fun l => (l.n, l.code))])
    (refs :=
      [(2, 0), (0, 39), (3, 16), (1, 44), (3, 23)])
    (imports :=
      [(5, 0o134300010231000420230003420400041430),
       (6, 0o232320020141300410241002320240041320300241340),
       (7, 0o223423020421420230434204230314031440130233110404223430),
       (6, 0o314340040131300110231003420230041420400341430),
       (7, 0o331111040122330410142301210342012340220142320401442230)])
    (CycleCode.dead_cons dead1 <|
      CycleCode.dead_cons dead2 <|
      CycleCode.dead_cons dead4 <|
      CycleCode.dead_cons dead9 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S2N1.RA1173
