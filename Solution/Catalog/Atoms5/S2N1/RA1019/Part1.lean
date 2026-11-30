/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S2N1.RA1019.Base
public import Solution.Catalog.Atoms5.S2N1.RA1019.Part0

/-!
# The refutation of $1019_{1316}$, part 1
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S2N1.RA1019

open Cslib.RelationAlgebra

/-- The lemmas of part 1. -/
def lemmas1 : List CycleCode.ChunkLemma :=
  [⟨5, 0o443100030431000330110004410200011120, 0, 1, 3, 3, [0o00300435012], [0]⟩,
   ⟨5, 0o434100030134000410110003410200013120, 0, 1, 3, 1, [0o10400453012], [0]⟩,
   ⟨5, 0o344300040142000310310003340100042110, 0, 1, 4, 1, [0o20300415203, 0o30300415203,
    0o40100014352], [0, 1, 2]⟩,
   ⟨5, 0o341100040431000330110001410200011120, 0, 1, 3, 3, [0o50100341250], [0]⟩,
   ⟨5, 0o144300010334000340310003440200043120, 0, 1, 1, 1, [0o60000234015], [0]⟩,
   ⟨5, 0o134100010134000410110003410200013120, 0, 1, 3, 1, [0o70400453012], [0]⟩,
   ⟨5, 0o344300040113000310310003140200044120, 0, 1, 1, 1, [0o11000234015], [0]⟩]

/-- The networks of the lemmas of part 1 are well formed and occur in no representation. -/
theorem dead1 : ∀ p ∈ lemmas1.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunk _
    (auts := auts)
    (prev :=
      [lemmas0.map (fun l => (l.n, l.code))])
    (refs :=
      [(0, 0), (0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (0, 6), (0, 7)])
    (imports :=
      [(6, 0o441340030413400330432001130210044420100332110),
       (6, 0o141430010341200340431001330210031420100421110),
       (6, 0o424330030141300210134003310110041410200443120),
       (6, 0o434330030141300410134003310110041410200443120),
       (6, 0o142410010331400340334002440310031440200133120),
       (6, 0o434210030141100410142003310110021310400112130),
       (6, 0o431340030143200410341001340210044320100321110),
       (6, 0o111430010341200140431001330210031420100421110)])
    (CycleCode.dead_cons dead0 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S2N1.RA1019
