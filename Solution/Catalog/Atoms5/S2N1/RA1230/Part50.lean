/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S2N1.RA1230.Base
public import Solution.Catalog.Atoms5.S2N1.RA1230.Part0
public import Solution.Catalog.Atoms5.S2N1.RA1230.Part39
public import Solution.Catalog.Atoms5.S2N1.RA1230.Part49

/-!
# The refutation of $1230_{1316}$, part 50
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S2N1.RA1230

open Cslib.RelationAlgebra

/-- The lemmas of part 50. -/
def lemmas50 : List CycleCode.ChunkLemma :=
  [⟨5, 0o443300030233000320330004440100044410, 0, 1, 1, 3, [0o01200140532, 0o00200342510,
    0o10500541032, 0o20500541032, 0o01200140523, 0o00200243510, 0o30000043215, 0o40200324510,
    0o50200423510, 0o10500541023, 0o20500541023, 0o50200432510], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9,
    10, 11]⟩]

/-- The networks of the lemmas of part 50 are well formed and occur in no representation. -/
theorem dead50 : ∀ p ∈ lemmas50.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunk _
    (auts := auts)
    (prev :=
      [lemmas0.map (fun l => (l.n, l.code)),
       lemmas39.map (fun l => (l.n, l.code)),
       lemmas49.map (fun l => (l.n, l.code))])
    (refs :=
      [(2, 3), (2, 1), (2, 2), (2, 4), (0, 15), (1, 0)])
    (imports :=
      [(6, 0o323330040443300230233004320310044440100444110),
       (6, 0o231320020334400440144001410440043330200233320),
       (6, 0o331320040334400440144001410440043330200233320),
       (6, 0o444110030443300330233003320330014440400144430),
       (6, 0o233330020333300440433004430310044440100444110),
       (6, 0o444330030233300320433003430310044440100444110)])
    (CycleCode.dead_cons dead0 <|
      CycleCode.dead_cons dead39 <|
      CycleCode.dead_cons dead49 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S2N1.RA1230
