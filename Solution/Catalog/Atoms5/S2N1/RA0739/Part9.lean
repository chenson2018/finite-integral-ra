/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S2N1.RA0739.Base
public import Solution.Catalog.Atoms5.S2N1.RA0739.Part5
public import Solution.Catalog.Atoms5.S2N1.RA0739.Part8

/-!
# The refutation of $739_{1316}$, part 9
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S2N1.RA739

open Cslib.RelationAlgebra

/-- The lemmas of part 9. -/
def lemmas9 : List CycleCode.ChunkLemma :=
  [⟨6, 0o343420040421200330313004240340031140300224340, 0, 1, 3, 1, [0o00500631540,
    0o10500631504, 0o20500635140], [0, 1, 2, 0, 1]⟩,
   ⟨6, 0o224440020344400240411003330110033110400331130, 0, 1, 1, 3, [0o30000530246,
    0o40100205364, 0o10500620453, 0o20500624035], [0, 1, 2, 3]⟩,
   ⟨6, 0o431420030321300440412001230120031110300242240, 0, 1, 3, 1, [0o00500641530,
    0o10500641503, 0o20500645130], [0, 1, 0, 1, 2]⟩]

/-- The networks of the lemmas of part 9 are well formed and occur in no representation. -/
theorem dead9 : ∀ p ∈ lemmas9.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunk _
    (auts := auts)
    (prev :=
      [lemmas5.map (fun l => (l.n, l.code)),
       lemmas8.map (fun l => (l.n, l.code))])
    (refs :=
      [(1, 0), (0, 15), (0, 16), (1, 1), (0, 19)])
    (imports :=
      [(6, 0o412240030133300110313002440320024140200344220),
       (6, 0o414420030133300110331003440230034420200241420),
       (6, 0o441440030313300340432001130130034410200342420),
       (6, 0o244210020144200310131003310320023440100121210),
       (6, 0o133230010311300440242004120240021320100442310)])
    (CycleCode.dead_cons dead5 <|
      CycleCode.dead_cons dead8 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S2N1.RA739
