/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S4N0.RA1688.Base
public import Solution.Catalog.Atoms5.S4N0.RA1688.Part2
public import Solution.Catalog.Atoms5.S4N0.RA1688.Part3
public import Solution.Catalog.Atoms5.S4N0.RA1688.Part4
public import Solution.Catalog.Atoms5.S4N0.RA1688.Part8

/-!
# The refutation of $1688_{3013}$, part 9
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S4N0.RA1688

open Cslib.RelationAlgebra

/-- The lemmas of part 9. -/
def lemmas9 : List CycleCode.ChunkLemma :=
  [⟨6, 0o211320020443300140344001430440033440200234420, 0, 1, 3, 2, [0o00200450612,
    0o10200001652, 0o20100005160, 0o00200450613, 0o10200001653, 0o30200320614, 0o40300326514,
    0o50300046510], [0, 1, 2, 1, 0, 1, 2, 1, 3, 4, 2, 4, 5, 6, 2, 7]⟩]

/-- The networks of the lemmas of part 9 are well formed and occur in no representation. -/
theorem dead9 : ∀ p ∈ lemmas9.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunk _
    (auts := auts)
    (prev :=
      [lemmas2.map (fun l => (l.n, l.code)),
       lemmas3.map (fun l => (l.n, l.code)),
       lemmas4.map (fun l => (l.n, l.code)),
       lemmas8.map (fun l => (l.n, l.code))])
    (refs :=
      [(1, 3), (2, 1), (0, 3), (3, 1), (3, 0), (2, 2)])
    (imports :=
      [(6, 0o231340020213100320324001130210033220400414140),
       (5, 0o232400020234000320310002330100044110), (4, 0o322000030220000220300002230),
       (6, 0o344440030444400440323004430210044220300443130),
       (6, 0o341440030414400440321001130320044230300441230),
       (5, 0o223300020323000230320003230200033220)])
    (CycleCode.dead_cons dead2 <|
      CycleCode.dead_cons dead3 <|
      CycleCode.dead_cons dead4 <|
      CycleCode.dead_cons dead8 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S4N0.RA1688
