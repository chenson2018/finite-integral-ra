/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S4N0.RA2820.Base
public import Solution.Catalog.Atoms5.S4N0.RA2820.Part2
public import Solution.Catalog.Atoms5.S4N0.RA2820.Part10
public import Solution.Catalog.Atoms5.S4N0.RA2820.Part17
public import Solution.Catalog.Atoms5.S4N0.RA2820.Part20

/-!
# The refutation of $2820_{3013}$, part 21
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S4N0.RA2820

open Cslib.RelationAlgebra

/-- The lemmas of part 21. -/
def lemmas21 : List CycleCode.ChunkLemma :=
  [⟨5, 0o423200040443000240320003430200023220, 0, 1, 4, 4, [0o01300415320, 0o11300415320,
    0o11300215340, 0o20500504231, 0o31400053142], [0, 1, 2, 3, 4]⟩]

/-- The networks of the lemmas of part 21 are well formed and occur in no representation. -/
theorem dead21 : ∀ p ∈ lemmas21.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunk _
    (auts := auts)
    (prev :=
      [lemmas2.map (fun l => (l.n, l.code)),
       lemmas10.map (fun l => (l.n, l.code)),
       lemmas17.map (fun l => (l.n, l.code)),
       lemmas20.map (fun l => (l.n, l.code))])
    (refs :=
      [(2, 2), (3, 0), (1, 0), (0, 0)])
    (imports :=
      [(6, 0o214330020442300140314004430420032140300334230),
       (6, 0o244330020442300440314004430420032140300334230),
       (6, 0o444240040223200420243004220430023440400423340),
       (5, 0o444400040444000440220004420300044230)])
    (CycleCode.dead_cons dead2 <|
      CycleCode.dead_cons dead10 <|
      CycleCode.dead_cons dead17 <|
      CycleCode.dead_cons dead20 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S4N0.RA2820
