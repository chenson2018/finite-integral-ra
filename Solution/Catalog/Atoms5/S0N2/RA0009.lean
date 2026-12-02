/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Catalog.Atoms5.S0N2.RA0009
public import Solution.Theory.Distinct
public import Solution.Theory.FastTable

/-!
# The integral relation algebra $9_{83}$ is representable
-/

@[expose] public section

namespace RACatalog.S0N2

open Cslib.RelationAlgebra IntegralAtom

/-- The mask of the cycles of `ra9`, which is the least labelling of its isomorphism
class. -/
theorem mask_ra9 :
    IsoClass.HasLeastMask (s := 0) (n := 2)
      [31, 93, 32, 94, 33, 34, 91, 92, 81, 41, 43, 83]
      ⟦⟨_, (inferInstance : LawfulAtomStructure ra9)⟩⟧ 0x18c9050ce08241082c9042c905041041 :=
  ⟨⟨_, _, rfl, by decide +kernel⟩, by decide +kernel⟩

/-- The table of $9_{83}$, a representation on 21 points: entry `c - 1` lists the rows of the atom
`c`, where row `x` is the number (`FastRef.words`) whose bit `y` is set when `c` is the atom from
`x` to `y`. -/
noncomputable def ra9Table : List (List (List ℕ)) :=
  [[[0x92492], [0x124924], [0x49249], [0x92492], [0x124924], [0x49249], [0x92492], [0x124924],
    [0x49249], [0x92492], [0x124924], [0x49249], [0x92492], [0x124924], [0x49249], [0x92492],
    [0x124924], [0x49249], [0x92492], [0x124924], [0x49249]],
   [[0x124924], [0x49249], [0x92492], [0x124924], [0x49249], [0x92492], [0x124924], [0x49249],
    [0x92492], [0x124924], [0x49249], [0x92492], [0x124924], [0x49249], [0x92492], [0x124924],
    [0x49249], [0x92492], [0x124924], [0x49249], [0x92492]],
   [[0x1048], [0x2090], [0x4120], [0x8240], [0x10480], [0x20900], [0x41200], [0x82400],
    [0x104800], [0x9001], [0x12002], [0x24004], [0x48008], [0x90010], [0x120020], [0x40041],
    [0x80082], [0x100104], [0x209], [0x412], [0x824]],
   [[0x48200], [0x90400], [0x120800], [0x41001], [0x82002], [0x104004], [0x8009], [0x10012],
    [0x20024], [0x40048], [0x80090], [0x100120], [0x241], [0x482], [0x904], [0x1208], [0x2410],
    [0x4820], [0x9040], [0x12080], [0x24100]]]

/-- The algebra $9_{83}$ is representable: the table `ra9Table` is a representation on 21 points,
which comes from a colouring of the group `Z21`. -/
theorem representable_ra9 : Representable (ComplexAlgebra ra9) :=
  IntegralAtom.representable_of_fastTable 0x18c9050ce08241082c9042c905041041 21
    ra9Table (by decide +kernel) (by decide +kernel)
    (FastTable.covered_of_checkRows (by decide +kernel))

end RACatalog.S0N2
