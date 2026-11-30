/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S2N1.RA1017.Base
public import Solution.Catalog.Atoms5.S2N1.RA1017.Part1
public import Solution.Catalog.Atoms5.S2N1.RA1017.Part2

/-!
# The refutation of $1017_{1316}$, part 3
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S2N1.RA1017

open Cslib.RelationAlgebra

/-- The lemmas of part 3. -/
def lemmas3 : List CycleCode.ChunkLemma :=
  [⟨5, 0o443100030231000320310004440100011110, 0, 1, 1, 4, [0o00100014052, 0o11000021045,
    0o20500514032], [0, 1, 2]⟩,
   ⟨5, 0o331400040231000420310001440100031110, 0, 1, 1, 4, [0o30100041052, 0o40400451032,
    0o50000021045], [0, 1, 2]⟩,
   ⟨5, 0o444100030241000320410003330400011130, 0, 1, 1, 1, [0o60100014052, 0o70000021045,
    0o100400154032], [0, 1, 2]⟩]

/-- The networks of the lemmas of part 3 are well formed and occur in no representation. -/
theorem dead3 : ∀ p ∈ lemmas3.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunk _
    (auts := auts)
    (prev :=
      [lemmas1.map (fun l => (l.n, l.code)),
       lemmas2.map (fun l => (l.n, l.code))])
    (refs :=
      [(0, 1), (0, 0), (1, 0), (0, 4), (1, 1), (0, 5), (0, 6), (0, 8), (1, 2)])
    (imports :=
      [(5, 0o413400030134000110110004410200033120), (5, 0o414400030134000110110003410200033120),
       (6, 0o441440030414400330144001110110033310200333120),
       (5, 0o141300010134000310110001410200043120),
       (6, 0o114330010414400130144003110110043310200433120),
       (5, 0o314300040113000110310003140200044120), (5, 0o341300040134000310110001410200043120),
       (5, 0o413300030431000130110004410200041120),
       (6, 0o134330010414400430144003110110043310200433120)])
    (CycleCode.dead_cons dead1 <|
      CycleCode.dead_cons dead2 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S2N1.RA1017
