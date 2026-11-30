/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S2N1.RA0738.Base
public import Solution.Catalog.Atoms5.S2N1.RA0738.Part9
public import Solution.Catalog.Atoms5.S2N1.RA0738.Part17

/-!
# The refutation of $738_{1316}$, part 18
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S2N1.RA738

open Cslib.RelationAlgebra

/-- The lemmas of part 18. -/
def lemmas18 : List CycleCode.ChunkLemma :=
  [⟨5, 0o443300030244000320440004330400043330, 0, 1, 3, 2, [0o00000032145, 0o00000023145,
    0o10000013245, 0o20300045132], [0, 1, 2, 3]⟩]

/-- The networks of the lemmas of part 18 are well formed and occur in no representation. -/
theorem dead18 : ∀ p ∈ lemmas18.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunk _
    (auts := auts)
    (prev :=
      [lemmas9.map (fun l => (l.n, l.code)),
       lemmas17.map (fun l => (l.n, l.code))])
    (refs :=
      [(1, 0), (1, 1), (0, 0)])
    (imports :=
      [(6, 0o333430040243400420432004330420034430100432210),
       (6, 0o333430040334200440234004420340033440100423310),
       (5, 0o334400040233000420330003440200034420)])
    (CycleCode.dead_cons dead9 <|
      CycleCode.dead_cons dead17 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S2N1.RA738
