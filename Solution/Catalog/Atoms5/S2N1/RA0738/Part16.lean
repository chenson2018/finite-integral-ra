/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S2N1.RA0738.Base
public import Solution.Catalog.Atoms5.S2N1.RA0738.Part9
public import Solution.Catalog.Atoms5.S2N1.RA0738.Part14
public import Solution.Catalog.Atoms5.S2N1.RA0738.Part15

/-!
# The refutation of $738_{1316}$, part 16
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S2N1.RA738

open Cslib.RelationAlgebra

/-- The lemmas of part 16. -/
def lemmas16 : List CycleCode.ChunkLemma :=
  [⟨5, 0o324300040433000230430003430300044440, 0, 1, 2, 4, [0o00500504213], [0]⟩,
   ⟨5, 0o333200040244000420440004330400023330, 0, 1, 4, 4, [0o10400053214, 0o20400054032,
    0o30100003254, 0o00100324051], [0, 1, 2, 3]⟩]

/-- The networks of the lemmas of part 16 are well formed and occur in no representation. -/
theorem dead16 : ∀ p ∈ lemmas16.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunk _
    (auts := auts)
    (prev :=
      [lemmas9.map (fun l => (l.n, l.code)),
       lemmas14.map (fun l => (l.n, l.code)),
       lemmas15.map (fun l => (l.n, l.code))])
    (refs :=
      [(2, 0), (2, 2), (0, 0), (1, 0)])
    (imports :=
      [(6, 0o244440020444400330243003320430033330400334430),
       (6, 0o433320030444100430244004320440043330400213330),
       (5, 0o334400040233000420330003440200034420), (4, 0o244000020440000330100003310)])
    (CycleCode.dead_cons dead9 <|
      CycleCode.dead_cons dead14 <|
      CycleCode.dead_cons dead15 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S2N1.RA738
