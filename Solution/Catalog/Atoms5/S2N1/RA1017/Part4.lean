/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S2N1.RA1017.Base
public import Solution.Catalog.Atoms5.S2N1.RA1017.Part1
public import Solution.Catalog.Atoms5.S2N1.RA1017.Part3

/-!
# The refutation of $1017_{1316}$, part 4
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S2N1.RA1017

open Cslib.RelationAlgebra

/-- The lemmas of part 4. -/
def lemmas4 : List CycleCode.ChunkLemma :=
  [⟨4, 0o441000030410000330100001110, 0, 1, 1, 2, [0o00100032041, 0o10100032041, 0o20300024130],
    [0, 1, 2]⟩,
   ⟨4, 0o134000010410000430100003110, 0, 1, 1, 2, [0o30100032041, 0o40000023014, 0o50300034120],
    [0, 1, 2]⟩,
   ⟨4, 0o334000040410000430100003110, 0, 1, 1, 2, [0o60100032041, 0o70100032041, 0o100300024130],
    [0, 1, 2]⟩]

/-- The networks of the lemmas of part 4 are well formed and occur in no representation. -/
theorem dead4 : ∀ p ∈ lemmas4.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunk _
    (auts := auts)
    (prev :=
      [lemmas1.map (fun l => (l.n, l.code)),
       lemmas3.map (fun l => (l.n, l.code))])
    (refs :=
      [(0, 1), (0, 0), (1, 0), (0, 4), (0, 3), (1, 1), (0, 6), (0, 7), (1, 2)])
    (imports :=
      [(5, 0o413400030134000110110004410200033120), (5, 0o414400030134000110110003410200033120),
       (5, 0o443100030231000320310004440100011110), (5, 0o141300010134000310110001410200043120),
       (5, 0o114400010431000130110003410200031120), (5, 0o331400040231000420310001440100031110),
       (5, 0o341300040134000310110001410200043120), (5, 0o343300040134000310110004410200043120),
       (5, 0o444100030241000320410003330400011130)])
    (CycleCode.dead_cons dead1 <|
      CycleCode.dead_cons dead3 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S2N1.RA1017
