/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S4N0.RA2949.Base
public import Solution.Catalog.Atoms5.S4N0.RA2949.Part15

/-!
# The refutation of $2949_{3013}$, part 16
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S4N0.RA2949

open Cslib.RelationAlgebra

/-- The lemmas of part 16. -/
def lemmas16 : List CycleCode.ChunkLemma :=
  [⟨4, 0o443000040340000430100003410, 0, 1, 1, 3, [0o00000003124, 0o10000030124], [0, 1]⟩,
   ⟨4, 0o344000030440000440300004430, 0, 1, 2, 4, [0o20000032104], [0]⟩,
   ⟨4, 0o342000030420000440100002210, 0, 1, 3, 4, [0o30200031402, 0o40000032014, 0o40000023014,
    0o50100003241], [0, 1, 2, 3]⟩]

/-- The networks of the lemmas of part 16 are well formed and occur in no representation. -/
theorem dead16 : ∀ p ∈ lemmas16.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunk _
    (auts := auts)
    (prev :=
      [lemmas15.map (fun l => (l.n, l.code))])
    (refs :=
      [(0, 5), (0, 6), (0, 7), (0, 15), (0, 16), (0, 17)])
    (imports :=
      [(5, 0o314100030441000140330004430200011320), (5, 0o344200030141000410330004430200021320),
       (5, 0o344100030441000440340004430200011420), (5, 0o412300040414000140310002130200034120),
       (5, 0o324400030241000220130004410400041340), (5, 0o223100020344000230440003440400014440)])
    (CycleCode.dead_cons dead15 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S4N0.RA2949
