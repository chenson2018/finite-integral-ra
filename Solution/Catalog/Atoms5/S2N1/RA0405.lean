/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Catalog.Atoms5.S2N1.RA0405
public import Solution.Theory.Distinct
public import Solution.Theory.FastRefinement

/-!
# The integral relation algebra $405_{1316}$ is representable
-/

@[expose] public section

namespace RACatalog.S2N1

open Cslib.RelationAlgebra IntegralAtom

/-- The mask of the cycles of `ra405`, which is the least labelling of its isomorphism
class. -/
theorem mask_ra405 :
    IsoClass.HasLeastMask (s := 2) (n := 1)
      [31, 62, 93, 94, 37, 56, 43, 83, 68, 88, 81, 87, 91, 92, 38, 58]
      ⟦⟨_, (inferInstance : LawfulAtomStructure ra405)⟩⟧ 0x1eff3d0ffbda47b9bb135e7745041041 :=
  ⟨⟨_, _, rfl, by decide +kernel⟩, by decide +kernel⟩

/-- The local strategy of $405_{1316}$: entry `a * k + b` of list `c` is `[]` unless `(a, b)` is a
pair of diversity atoms whose product contains `c`, and is otherwise the number (`FastRef.words`)
whose base 16 digit `p * k + q` is the label of the edge from a new point witnessing `(a, b)` to a
point reached by `p` and left by `q`. -/
def ra405Strategy : List (List (List ℕ)) :=
  [[[], [], [], [], [], [], [0x2000000000000, 0x40003000], [], [], [], [], [], [0x1000000,
    0x30003000], [], [], [], [], [], [], [0x2000001000000, 0x40000000], [], [], [],
    [0x2000001000000, 0x3000], []],
   [[], [], [], [], [], [], [], [0x303103300000000, 0x330103331], [0x302103020000000,
    0x340103421], [0x302100420000000, 0x340103421], [], [0x303001110000000, 0x330303333],
    [0x300404440000000, 0x330403334], [], [0x4404420000000, 0x340403424], [],
    [0x202201110000000, 0x440403330], [0x303403130000000, 0x330403304], [0x303301110000000,
    0x330303033], [0x304403320000000, 0x340400444], [], [0x202201110000000, 0x440003333], [],
    [0x303301110000000, 0x300303333], [0x303301130000000, 0x30303333]],
   [[], [], [], [], [], [], [0x330300330000000, 0x333303330], [0x220200404000000, 0x444403330],
    [0x330100033000000, 0x333103330], [], [], [0x340000424000000, 0x342403420], [],
    [0x300300111000000, 0x333303330], [0x40100421000000, 0x342103420], [], [],
    [0x220200111000000, 0x444403300], [0x330300111000000, 0x333303030], [0x330300131000000,
    0x333300330], [], [0x330300113000000, 0x333003330], [0x220200111000000, 0x440403330],
    [0x330300111000000, 0x303303330], [0x330300131000000, 0x33303330]],
   [[], [], [], [], [], [], [0x333003330000000, 0x333303333], [0x333003304000000, 0x333403334],
    [0x333003033000000, 0x333103331], [0x333000333000000, 0x333103331], [], [],
    [0x330004444000000, 0x333403334], [0x303001111000000, 0x333303333], [0x44004424000000,
    0x342403424], [], [0x333001113000000, 0x333303330], [0x333003331000000, 0x333103301],
    [0x222001111000000, 0x444403033], [0x342003421000000, 0x342100421], [], [0x333001113000000,
    0x333003333], [0x333003331000000, 0x330103331], [0x222001111000000, 0x404403333],
    [0x333001131000000, 0x33303333]],
   [[], [], [], [], [], [], [0x333303300000000, 0x333303333], [], [0x333103003000000,
    0x333103331], [0x333100303000000, 0x333103331], [], [0x333004404000000, 0x333303333],
    [0x330404404000000, 0x333403334], [0x303301101000000, 0x333303333], [0x33301101000000,
    0x333303333], [], [0x333301103000000, 0x333303330], [0x333403104000000, 0x333403304],
    [0x333301101000000, 0x333303033], [0x222201101000000, 0x444400333], [], [0x333301103000000,
    0x333003333], [0x333103301000000, 0x330103331], [0x333301101000000, 0x303303333],
    [0x222201101000000, 0x44403333]]]

/-- The algebra $405_{1316}$ is representable: the table is a local strategy, which gives a
representation on a countable set. -/
theorem representable_ra405 : Representable (ComplexAlgebra ra405) :=
  IntegralAtom.representable_of_fastStrategy [0, 1, 2, 4, 3]
    (FastRef.words [0xbb135e7745041041, 0x1eff3d0ffbda47b9])
    ra405Strategy (by decide +kernel) (by decide +kernel) (FastRef.allParts (by decide +kernel))

end RACatalog.S2N1
