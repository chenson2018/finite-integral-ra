/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Catalog.Atoms5.S2N1.RA0393
public import Solution.Theory.Distinct
public import Solution.Theory.FastRefinement

/-!
# The integral relation algebra $393_{1316}$ is representable
-/

@[expose] public section

namespace RACatalog.S2N1

open Cslib.RelationAlgebra IntegralAtom

/-- The mask of the cycles of `ra393`, which is the least labelling of its isomorphism
class. -/
theorem mask_ra393 :
    IsoClass.HasLeastMask (s := 2) (n := 1)
      [31, 62, 93, 94, 37, 56, 43, 83, 68, 88, 81, 87, 91, 92, 38, 58]
      ⟦⟨_, (inferInstance : LawfulAtomStructure ra393)⟩⟧ 0x1eff3d0ffbda47b9ba135e66c5041041 :=
  ⟨⟨_, _, rfl, by decide +kernel⟩, by decide +kernel⟩

/-- The local strategy of $393_{1316}$: entry `a * k + b` of list `c` is `[]` unless `(a, b)` is a
pair of diversity atoms whose product contains `c`, and is otherwise the number (`FastRef.words`)
whose base 16 digit `p * k + q` is the label of the edge from a new point witnessing `(a, b)` to a
point reached by `p` and left by `q`. -/
def ra393Strategy : List (List (List ℕ)) :=
  [[[], [], [], [], [], [], [0x2000000000000, 0x40003000], [], [], [], [], [], [0x2000000,
    0x40004000], [], [], [], [], [], [], [0x2000001000000, 0x40000000], [], [], [],
    [0x2000001000000, 0x3000], []],
   [[], [], [], [], [], [], [0x202001100000000, 0x440403333], [], [0x202001001000000,
    0x440403333], [0x202000101000000, 0x440403333], [], [], [0x300002202000000, 0x440404444],
    [], [0x3002202000000, 0x440204444], [], [0x202001101000000, 0x440403330],
    [0x303002202000000, 0x440404404], [0x202001101000000, 0x440403033], [0x202001101000000,
    0x440400333], [], [0x202001101000000, 0x440003333], [], [0x202001101000000, 0x400403333],
    [0x202001101000000, 0x40403333]],
   [[], [], [], [], [], [], [], [0x220200100000000, 0x444403330], [0x330300010000000,
    0x331303310], [], [], [0x340000420000000, 0x342103420], [], [0x300300220000000,
    0x442404440], [0x30300220000000, 0x444404440], [], [], [0x220200110000000, 0x444403300],
    [0x330300110000000, 0x333103030], [0x330300220000000, 0x444400440], [], [0x330100130000000,
    0x333003330], [0x220200110000000, 0x440403330], [0x330300110000000, 0x303103330],
    [0x330100130000000, 0x33103330]],
   [[], [], [], [], [], [], [0x333001130000000, 0x333103333], [0x333003104000000, 0x333403334],
    [0x222001011000000, 0x444403333], [0x222000131000000, 0x444403333], [], [],
    [0x330002242000000, 0x444404444], [0x303002224000000, 0x444404444], [0x33002222000000,
    0x444404444], [], [0x342003421000000, 0x342103420], [0x333002432000000, 0x443404404],
    [0x222001111000000, 0x444403033], [0x342003421000000, 0x342100421], [], [0x333001131000000,
    0x333003333], [0x333003134000000, 0x330403334], [0x222001111000000, 0x404403333],
    [0x222001131000000, 0x44403333]],
   [[], [], [], [], [], [], [0x333301100000000, 0x333103333], [], [0x333301001000000,
    0x333103333], [0x222200101000000, 0x444403333], [], [0x333002404000000, 0x443404434],
    [0x330402202000000, 0x444404444], [0x303302204000000, 0x444404444], [0x33302202000000,
    0x444404444], [], [0x333301101000000, 0x333103330], [0x333402202000000, 0x444404404],
    [0x333301101000000, 0x333103033], [0x222201101000000, 0x444400333], [], [0x333301101000000,
    0x333003333], [0x333403104000000, 0x330403334], [0x333301101000000, 0x303103333],
    [0x222201101000000, 0x44403333]]]

/-- The algebra $393_{1316}$ is representable: the table is a local strategy, which gives a
representation on a countable set. -/
theorem representable_ra393 : Representable (ComplexAlgebra ra393) :=
  IntegralAtom.representable_of_fastStrategy [0, 1, 2, 4, 3]
    (FastRef.words [0xba135e66c5041041, 0x1eff3d0ffbda47b9])
    ra393Strategy (by decide +kernel) (by decide +kernel) (FastRef.allParts (by decide +kernel))

end RACatalog.S2N1
