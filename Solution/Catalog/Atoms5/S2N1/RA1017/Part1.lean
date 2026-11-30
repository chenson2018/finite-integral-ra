/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S2N1.RA1017.Base
public import Solution.Catalog.Atoms5.S2N1.RA1017.Part0

/-!
# The refutation of $1017_{1316}$, part 1
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S2N1.RA1017

open Cslib.RelationAlgebra

/-- The lemmas of part 1. -/
def lemmas1 : List CycleCode.ChunkLemma :=
  [⟨5, 0o414400030134000110110003410200033120, 0, 1, 1, 3, [0o00500541230], [0]⟩,
   ⟨5, 0o413400030134000110110004410200033120, 0, 1, 1, 3, [0o10500543102], [0]⟩,
   ⟨5, 0o444100030441000330310003340200011120, 0, 1, 1, 1, [0o11100134250], [0]⟩,
   ⟨5, 0o114400010431000130110003410200031120, 0, 1, 3, 3, [0o00100341250], [0]⟩,
   ⟨5, 0o141300010134000310110001410200043120, 0, 1, 1, 3, [0o20400453102], [0]⟩,
   ⟨5, 0o314300040113000110310003140200044120, 0, 1, 1, 1, [0o20000234015], [0]⟩,
   ⟨5, 0o341300040134000310110001410200043120, 0, 1, 1, 3, [0o30400453102], [0]⟩,
   ⟨5, 0o343300040134000310110004410200043120, 0, 1, 1, 3, [0o40400451230], [0]⟩,
   ⟨5, 0o413300030431000130110004410200041120, 0, 1, 1, 4, [0o50100412350], [0]⟩]

/-- The networks of the lemmas of part 1 are well formed and occur in no representation. -/
theorem dead1 : ∀ p ∈ lemmas1.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunk _
    (auts := auts)
    (prev :=
      [lemmas0.map (fun l => (l.n, l.code))])
    (refs :=
      [(0, 0), (0, 1), (0, 2), (0, 3), (0, 4), (0, 5)])
    (imports :=
      [(6, 0o134210010414400430142003110110023310400132130),
       (6, 0o443120030434100330341004440210013320100211110),
       (6, 0o111340010431200130341001440210041320100321110),
       (6, 0o131340010431200430341001440210041320100321110),
       (6, 0o434330030342100440142003310110042310400412130),
       (6, 0o314130040143200110341003340210014320100421110)])
    (CycleCode.dead_cons dead0 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S2N1.RA1017
