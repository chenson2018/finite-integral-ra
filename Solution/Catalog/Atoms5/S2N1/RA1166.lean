/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Catalog.Atoms5.S2N1.RA1166
public import Solution.Theory.Distinct
public import Solution.Theory.Patches

/-!
# The integral relation algebra $1166_{1316}$ is representable
-/

@[expose] public section

namespace RACatalog.S2N1

open Cslib.RelationAlgebra IntegralAtom

/-- The mask of the cycles of `ra1166`, which is the least labelling of its isomorphism
class. -/
theorem mask_ra1166 :
    IsoClass.HasLeastMask (s := 2) (n := 1)
      [31, 62, 93, 94, 37, 56, 43, 83, 68, 88, 81, 87, 91, 92, 38, 58]
      ⟦⟨_, (inferInstance : LawfulAtomStructure ra1166)⟩⟧ 0x16dbbd0dbade43ad9d13ded7c5041041 :=
  ⟨⟨_, _, rfl, by decide +kernel⟩, by decide +kernel⟩

/-- The certificate of patches of $1166_{1316}$: a triangle-free b-graph in which points at distance
two are arrows and farther points a, the b-neighbours of each point are ordered by the arrows, and
every b-edge lies on pentagons oriented both ways; the patches attach leaves, join far points by
paths of three b-edges and close pentagons, and every arrow keeps a b;b midpoint. The fine atoms are
the atoms of the algebra. The patches, attached to networks of fine atoms that keep the demands of
`witnessed` witnessed, witness every cycle by the plans. -/
noncomputable def ra1166Patches : Patches.Data where
  m := 5
  conv := [0, 1, 2, 4, 3]
  cycles := FastRef.words
    [0x9d13ded7c5041041, 0x16dbbd0dbade43ad]
  proj := [0, 1, 2, 3, 4]
  witnessed := FastRef.words
    [0x0, 0x1000000800000]
  tiles := [
    ⟨0, [[0]],
      [[2, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1]]⟩,
    ⟨0, [[0]],
      [[2, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 4, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1]]⟩,
    ⟨2, [[0]],
      [[0, 0, 2, 0, 0, 0, 1, 0, 1, 1, 3, 0, 0, 3, 4, 0, 1, 1, 0, 1, 0, 1, 1, 1, 0]]⟩,
    ⟨2, [[0]],
      [[0, 0, 2, 0, 0, 0, 1, 0, 1, 1, 4, 0, 0, 3, 4, 0, 1, 1, 0, 1, 0, 1, 1, 1, 0]]⟩,
    ⟨1, [[0, 2], [2, 0]],
      [[0, 2, 0, 0, 0, 3, 1, 1, 1, 1, 0, 3, 0, 3, 3, 0, 1, 1, 1, 1, 0, 1, 1, 1, 1],
       [0, 4, 0, 0, 0, 2, 1, 4, 1, 1, 0, 1, 0, 1, 1, 0, 1, 4, 1, 1, 0, 1, 4, 1, 1]]⟩,
    ⟨1, [[0, 2], [2, 0]],
      [[0, 2, 0, 0, 0, 3, 1, 1, 1, 1, 0, 3, 0, 3, 3, 0, 1, 1, 1, 1, 0, 1, 1, 1, 1],
       [0, 3, 0, 0, 0, 2, 1, 3, 1, 1, 0, 1, 0, 1, 1, 0, 1, 3, 1, 1, 0, 1, 3, 1, 1]]⟩,
    ⟨1, [[0, 2], [2, 0]],
      [[0, 2, 0, 0, 0, 4, 1, 1, 1, 1, 0, 4, 0, 4, 4, 0, 1, 1, 1, 1, 0, 1, 1, 1, 1],
       [0, 4, 0, 0, 0, 2, 1, 4, 1, 1, 0, 1, 0, 1, 1, 0, 1, 4, 1, 1, 0, 1, 4, 1, 1]]⟩,
    ⟨3, [[0, 2], [2, 0]],
      [[0, 0, 0, 0, 2, 0, 1, 1, 1, 1, 0, 3, 3, 3, 0, 4, 1, 0, 1, 1, 0, 1, 1, 0, 1],
       [0, 0, 0, 0, 3, 0, 1, 4, 1, 1, 0, 1, 4, 1, 0, 2, 1, 0, 1, 1, 0, 1, 4, 0, 1]]⟩,
    ⟨4, [[0, 2], [2, 0]],
      [[0, 0, 0, 2, 0, 0, 1, 1, 1, 1, 0, 4, 4, 0, 4, 0, 1, 1, 1, 0, 3, 1, 0, 1, 1],
       [0, 0, 0, 4, 0, 0, 1, 3, 1, 1, 0, 1, 3, 0, 1, 0, 1, 3, 1, 0, 2, 1, 0, 1, 1]]⟩,
    ⟨2, [[0, 2, 4], [2, 0, 2], [3, 2, 0]],
      [[0, 0, 2, 0, 0, 0, 1, 0, 1, 1, 3, 0, 0, 3, 3, 0, 1, 1, 0, 1, 0, 1, 1, 1, 0],
       [0, 0, 3, 0, 0, 0, 1, 0, 1, 1, 4, 0, 0, 1, 1, 0, 1, 1, 0, 1, 0, 1, 1, 1, 0],
       [0, 0, 4, 0, 0, 0, 1, 0, 1, 1, 2, 0, 0, 1, 1, 0, 1, 4, 0, 1, 0, 1, 4, 1, 0]]⟩,
    ⟨2, [[0, 2, 3], [2, 0, 2], [4, 2, 0]],
      [[0, 0, 2, 0, 0, 0, 1, 0, 1, 1, 4, 0, 0, 4, 4, 0, 1, 1, 0, 1, 0, 1, 1, 1, 0],
       [0, 0, 4, 0, 0, 0, 1, 0, 1, 1, 3, 0, 0, 1, 1, 0, 1, 1, 0, 1, 0, 1, 1, 1, 0],
       [0, 0, 3, 0, 0, 0, 1, 0, 1, 1, 2, 0, 0, 1, 1, 0, 1, 3, 0, 1, 0, 1, 3, 1, 0]]⟩]
  seeds := FastRef.words
    [0x10000004000001, 0x1000000800000]
  plans := [
    [[0, 0, 0, 1, 1], [0, 0, 0], [9, 0, 3], [7, 3, 5]], [[0, 0, 0, 2, 2], [0, 0, 0]],
    [[0, 0, 0, 3, 4], [0, 0, 0], [9, 0, 3]], [[0, 0, 0, 4, 3], [0, 0, 0], [9, 0, 3]],
    [[1, 0, 1, 1, 1], [4, 0, 1], [9, 3, 4]], [[1, 0, 1, 1, 2], [0, 1, 1]],
    [[1, 0, 1, 1, 3], [4, 0, 1], [9, 1, 4]], [[1, 0, 1, 1, 4], [4, 0, 1], [9, 1, 4]],
    [[1, 0, 1, 2, 1], [0, 0, 0]], [[1, 0, 1, 2, 3], [4, 0, 1]], [[1, 0, 1, 2, 4], [6, 0, 1]],
    [[1, 0, 1, 3, 1], [0, 0, 0], [9, 0, 3]], [[1, 0, 1, 3, 2], [4, 0, 1]],
    [[1, 0, 1, 3, 3], [5, 0, 1], [8, 0, 4]], [[1, 0, 1, 3, 4], [0, 0, 0], [4, 1, 3]],
    [[1, 0, 1, 4, 1], [0, 0, 0], [9, 0, 3]], [[1, 0, 1, 4, 2], [5, 0, 1]],
    [[1, 0, 1, 4, 3], [0, 0, 0], [5, 1, 3]], [[1, 0, 1, 4, 4], [4, 0, 1], [7, 0, 4]],
    [[2, 0, 2, 1, 1], [9, 0, 1], [9, 3, 4]], [[2, 0, 2, 1, 3], [9, 0, 1], [7, 1, 4]],
    [[2, 0, 2, 1, 4], [9, 0, 1], [9, 1, 5]], [[2, 0, 2, 2, 3], [0, 0, 0]],
    [[2, 0, 2, 2, 4], [1, 0, 0]], [[2, 0, 2, 3, 1], [0, 0, 0], [9, 0, 3]],
    [[2, 0, 2, 3, 2], [9, 0, 1]], [[2, 0, 2, 3, 3], [10, 0, 1]],
    [[2, 0, 2, 4, 1], [0, 0, 0], [9, 0, 3]], [[2, 0, 2, 4, 2], [10, 0, 1]],
    [[2, 0, 2, 4, 4], [9, 0, 1]], [[3, 2, 2, 1, 1], [7, 0, 1], [9, 3, 4]],
    [[3, 2, 2, 1, 2], [0, 1, 1]], [[3, 2, 2, 1, 3], [9, 1, 2]], [[3, 2, 2, 1, 4], [10, 1, 2]],
    [[3, 2, 2, 2, 1], [0, 0, 0]], [[3, 2, 2, 2, 4], [7, 0, 1]], [[3, 2, 2, 3, 1], [10, 0, 2]],
    [[3, 2, 2, 3, 3], [3, 2, 0]], [[3, 2, 2, 3, 4], [9, 0, 2]], [[3, 2, 2, 4, 1], [9, 0, 2]],
    [[3, 2, 2, 4, 2], [7, 0, 1]], [[3, 2, 2, 4, 3], [10, 0, 2]],
    [[4, 2, 2, 1, 1], [8, 0, 1], [9, 3, 4]], [[4, 2, 2, 1, 2], [0, 1, 1]],
    [[4, 2, 2, 1, 3], [9, 1, 2]], [[4, 2, 2, 1, 4], [10, 1, 2]], [[4, 2, 2, 2, 1], [0, 0, 0]],
    [[4, 2, 2, 2, 3], [8, 0, 1]], [[4, 2, 2, 3, 1], [10, 0, 2]], [[4, 2, 2, 3, 2], [8, 0, 1]],
    [[4, 2, 2, 3, 4], [9, 0, 2]], [[4, 2, 2, 4, 1], [9, 0, 2]], [[4, 2, 2, 4, 3], [10, 0, 2]],
    [[4, 2, 2, 4, 4], [2, 2, 0]]]

set_option Elab.async false

/-- The check of the patch 0 of `ra1166Patches`. -/
theorem ra1166_tile0 : ra1166Patches.checkTile 5 0 = true := by
  decide +kernel

/-- The check of the patch 1 of `ra1166Patches`. -/
theorem ra1166_tile1 : ra1166Patches.checkTile 5 1 = true := by
  decide +kernel

/-- The check of the patch 2 of `ra1166Patches`. -/
theorem ra1166_tile2 : ra1166Patches.checkTile 5 2 = true := by
  decide +kernel

/-- The check of the patch 3 of `ra1166Patches`. -/
theorem ra1166_tile3 : ra1166Patches.checkTile 5 3 = true := by
  decide +kernel

/-- The check of the patch 4 of `ra1166Patches`. -/
theorem ra1166_tile4 : ra1166Patches.checkTile 5 4 = true := by
  decide +kernel

/-- The check of the patch 5 of `ra1166Patches`. -/
theorem ra1166_tile5 : ra1166Patches.checkTile 5 5 = true := by
  decide +kernel

/-- The check of the patch 6 of `ra1166Patches`. -/
theorem ra1166_tile6 : ra1166Patches.checkTile 5 6 = true := by
  decide +kernel

/-- The check of the patch 7 of `ra1166Patches`. -/
theorem ra1166_tile7 : ra1166Patches.checkTile 5 7 = true := by
  decide +kernel

/-- The check of the patch 8 of `ra1166Patches`. -/
theorem ra1166_tile8 : ra1166Patches.checkTile 5 8 = true := by
  decide +kernel

/-- The check of the patch 9 of `ra1166Patches`. -/
theorem ra1166_tile9 : ra1166Patches.checkTile 5 9 = true := by
  decide +kernel

/-- The check of the patch 10 of `ra1166Patches`. -/
theorem ra1166_tile10 : ra1166Patches.checkTile 5 10 = true := by
  decide +kernel

/-- The check of the plans 0 to 15 of `ra1166Patches`. -/
theorem ra1166_plans0 : ra1166Patches.checkPlans 5 0 16 = true := by
  decide +kernel

/-- The check of the plans 16 to 31 of `ra1166Patches`. -/
theorem ra1166_plans1 : ra1166Patches.checkPlans 5 16 16 = true := by
  decide +kernel

/-- The check of the plans 32 to 47 of `ra1166Patches`. -/
theorem ra1166_plans2 : ra1166Patches.checkPlans 5 32 16 = true := by
  decide +kernel

/-- The check of the plans 48 to 53 of `ra1166Patches`. -/
theorem ra1166_plans3 : ra1166Patches.checkPlans 5 48 6 = true := by
  decide +kernel

/-- The algebra $1166_{1316}$ is representable: the certificate of patches `ra1166Patches` passes
its checks, which gives a representation on the natural numbers. -/
theorem representable_ra1166 : Representable (ComplexAlgebra ra1166) :=
  IntegralAtom.representable_of_patches ra1166Patches (by decide +kernel)
    (FastRef.allLt_succ ra1166_tile10 <|
      FastRef.allLt_succ ra1166_tile9 <|
      FastRef.allLt_succ ra1166_tile8 <|
      FastRef.allLt_succ ra1166_tile7 <|
      FastRef.allLt_succ ra1166_tile6 <|
      FastRef.allLt_succ ra1166_tile5 <|
      FastRef.allLt_succ ra1166_tile4 <|
      FastRef.allLt_succ ra1166_tile3 <|
      FastRef.allLt_succ ra1166_tile2 <|
      FastRef.allLt_succ ra1166_tile1 <|
      FastRef.allLt_succ ra1166_tile0 <|
      FastRef.allLt_zero)
    54 (by decide +kernel)
    (Patches.Data.checkPlan_batch ra1166_plans3 <|
      Patches.Data.checkPlan_batch ra1166_plans2 <|
      Patches.Data.checkPlan_batch ra1166_plans1 <|
      Patches.Data.checkPlan_batch ra1166_plans0 <|
      Patches.Data.checkPlan_zero)
    (by decide +kernel)

end RACatalog.S2N1
