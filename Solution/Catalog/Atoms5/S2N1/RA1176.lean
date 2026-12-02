/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Catalog.Atoms5.S2N1.RA1176
public import Solution.Theory.Distinct
public import Solution.Theory.Patches

/-!
# The integral relation algebra $1176_{1316}$ is representable
-/

@[expose] public section

namespace RACatalog.S2N1

open Cslib.RelationAlgebra IntegralAtom

/-- The mask of the cycles of `ra1176`, which is the least labelling of its isomorphism
class. -/
theorem mask_ra1176 :
    IsoClass.HasLeastMask (s := 2) (n := 1)
      [31, 62, 93, 94, 37, 56, 43, 83, 68, 88, 81, 87, 91, 92, 38, 58]
      ⟦⟨_, (inferInstance : LawfulAtomStructure ra1176)⟩⟧ 0x1edbbd0dfade43addd13ded7c5041041 :=
  ⟨⟨_, _, rfl, by decide +kernel⟩, by decide +kernel⟩

/-- The certificate of patches of $1176_{1316}$: a tree of three-point lines with a cyclic order on
each line and a tournament on the lines through each point: two points on a line are b, refined into
a converse pair by the cyclic order, two points on lines that meet at a third point are an arrow,
oriented by the tournament there and the positions of the two points on their lines, and other
points are a. The fine atoms `1' a b b~ r r~` (numbered from `0`), with the diversity cycles `aaa`
`aab` `aar` `abr` `abr~` `ab~r` `ab~r~` `arr` `arr~` `ar~r~` `bbb~` `bbr` `bbr~` `bb~r` `brb` `brr~`
`br~r` `rrr` `rrr~`, stand for the atoms `[0, 1, 2, 2, 3, 4]` of the algebra. The patches, attached
to networks of fine atoms that keep the demands of `witnessed` witnessed, witness every cycle by the
plans. -/
noncomputable def ra1176Patches : Patches.Data where
  m := 6
  conv := [0, 1, 3, 2, 5, 4]
  cycles := FastRef.words
    [0xecb2fc2810204081, 0x31c887aec78c84fb, 0xfa0cfebaef907aed, 0xfb379e]
  proj := [0, 1, 2, 2, 3, 4]
  witnessed := FastRef.words
    [0x4000000000000000, 0x405000000800000, 0x4600]
  tiles := [
    ⟨0, [[0, 2], [3, 0]],
      [[3, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 4, 0, 0, 0, 0, 0, 0, 5, 0, 0, 0, 0, 0, 0, 1, 0, 0,
        0, 0, 0, 0, 1],
       [2, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 5, 0, 0, 0, 0, 0, 0, 4, 0, 0, 0, 0, 0, 0, 1, 0, 0,
        0, 0, 0, 0, 1]]⟩,
    ⟨1, [[0, 2, 2, 3, 4], [3, 0, 5, 2, 3], [3, 4, 0, 5, 1], [2, 3, 4, 0, 5],
         [5, 2, 1, 4, 0]],
      [[0, 3, 0, 0, 0, 0, 5, 1, 1, 1, 1, 1, 0, 4, 0, 0, 4, 4, 0, 5, 0, 0, 5, 5, 0, 1, 1, 1, 1, 1, 0,
        1, 1, 1, 1, 1],
       [0, 4, 0, 0, 0, 0, 2, 1, 5, 4, 1, 1, 0, 1, 0, 0, 1, 1, 0, 1, 0, 0, 1, 1, 0, 1, 5, 4, 1, 1, 0,
        1, 5, 4, 1, 1],
       [0, 2, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 0, 5, 0, 0, 5, 5, 0, 4, 0, 0, 4, 4, 0, 1, 1, 1, 1, 1, 0,
        1, 1, 1, 1, 1],
       [0, 5, 0, 0, 0, 0, 4, 1, 1, 1, 1, 1, 0, 1, 0, 0, 1, 1, 0, 1, 0, 0, 1, 1, 0, 1, 1, 1, 1, 1, 0,
        1, 1, 1, 1, 1],
       [0, 1, 0, 0, 0, 0, 3, 1, 4, 5, 1, 1, 0, 1, 0, 0, 1, 1, 0, 1, 0, 0, 1, 1, 0, 1, 4, 5, 1, 1, 0,
        1, 4, 5, 1, 1]]⟩,
    ⟨1, [[0, 2, 2, 3, 4], [3, 0, 5, 2, 3], [3, 4, 0, 5, 1], [2, 3, 4, 0, 5],
         [5, 2, 1, 4, 0]],
      [[0, 3, 0, 0, 0, 0, 5, 1, 1, 1, 1, 1, 0, 4, 0, 0, 4, 4, 0, 5, 0, 0, 5, 5, 0, 1, 1, 1, 1, 1, 0,
        1, 1, 1, 1, 1],
       [0, 4, 0, 0, 0, 0, 2, 1, 4, 5, 1, 1, 0, 1, 0, 0, 1, 1, 0, 1, 0, 0, 1, 1, 0, 1, 4, 5, 1, 1, 0,
        1, 4, 5, 1, 1],
       [0, 2, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 0, 5, 0, 0, 5, 5, 0, 4, 0, 0, 4, 4, 0, 1, 1, 1, 1, 1, 0,
        1, 1, 1, 1, 1],
       [0, 5, 0, 0, 0, 0, 4, 1, 1, 1, 1, 1, 0, 1, 0, 0, 1, 1, 0, 1, 0, 0, 1, 1, 0, 1, 1, 1, 1, 1, 0,
        1, 1, 1, 1, 1],
       [0, 1, 0, 0, 0, 0, 3, 1, 5, 4, 1, 1, 0, 1, 0, 0, 1, 1, 0, 1, 0, 0, 1, 1, 0, 1, 5, 4, 1, 1, 0,
        1, 5, 4, 1, 1]]⟩,
    ⟨1, [[0, 2, 2, 3, 5], [3, 0, 5, 2, 3], [3, 4, 0, 5, 1], [2, 3, 4, 0, 4],
         [4, 2, 1, 5, 0]],
      [[0, 3, 0, 0, 0, 0, 4, 1, 1, 1, 1, 1, 0, 4, 0, 0, 4, 4, 0, 5, 0, 0, 5, 5, 0, 1, 1, 1, 1, 1, 0,
        1, 1, 1, 1, 1],
       [0, 4, 0, 0, 0, 0, 2, 1, 5, 4, 1, 1, 0, 1, 0, 0, 1, 1, 0, 1, 0, 0, 1, 1, 0, 1, 5, 4, 1, 1, 0,
        1, 5, 4, 1, 1],
       [0, 2, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 0, 5, 0, 0, 5, 5, 0, 4, 0, 0, 4, 4, 0, 1, 1, 1, 1, 1, 0,
        1, 1, 1, 1, 1],
       [0, 5, 0, 0, 0, 0, 5, 1, 1, 1, 1, 1, 0, 1, 0, 0, 1, 1, 0, 1, 0, 0, 1, 1, 0, 1, 1, 1, 1, 1, 0,
        1, 1, 1, 1, 1],
       [0, 1, 0, 0, 0, 0, 3, 1, 4, 5, 1, 1, 0, 1, 0, 0, 1, 1, 0, 1, 0, 0, 1, 1, 0, 1, 4, 5, 1, 1, 0,
        1, 4, 5, 1, 1]]⟩,
    ⟨1, [[0, 2, 2, 3, 4], [3, 0, 4, 2, 3], [3, 5, 0, 4, 1], [2, 3, 5, 0, 5],
         [5, 2, 1, 4, 0]],
      [[0, 3, 0, 0, 0, 0, 5, 1, 1, 1, 1, 1, 0, 4, 0, 0, 4, 4, 0, 5, 0, 0, 5, 5, 0, 1, 1, 1, 1, 1, 0,
        1, 1, 1, 1, 1],
       [0, 5, 0, 0, 0, 0, 2, 1, 5, 4, 1, 1, 0, 1, 0, 0, 1, 1, 0, 1, 0, 0, 1, 1, 0, 1, 5, 4, 1, 1, 0,
        1, 5, 4, 1, 1],
       [0, 2, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 0, 5, 0, 0, 5, 5, 0, 4, 0, 0, 4, 4, 0, 1, 1, 1, 1, 1, 0,
        1, 1, 1, 1, 1],
       [0, 4, 0, 0, 0, 0, 4, 1, 1, 1, 1, 1, 0, 1, 0, 0, 1, 1, 0, 1, 0, 0, 1, 1, 0, 1, 1, 1, 1, 1, 0,
        1, 1, 1, 1, 1],
       [0, 1, 0, 0, 0, 0, 3, 1, 4, 5, 1, 1, 0, 1, 0, 0, 1, 1, 0, 1, 0, 0, 1, 1, 0, 1, 4, 5, 1, 1, 0,
        1, 4, 5, 1, 1]]⟩,
    ⟨1, [[0, 2, 2, 3, 4], [3, 0, 4, 2, 3], [3, 5, 0, 4, 1], [2, 3, 5, 0, 5],
         [5, 2, 1, 4, 0]],
      [[0, 3, 0, 0, 0, 0, 5, 1, 1, 1, 1, 1, 0, 4, 0, 0, 4, 4, 0, 5, 0, 0, 5, 5, 0, 1, 1, 1, 1, 1, 0,
        1, 1, 1, 1, 1],
       [0, 5, 0, 0, 0, 0, 2, 1, 4, 5, 1, 1, 0, 1, 0, 0, 1, 1, 0, 1, 0, 0, 1, 1, 0, 1, 4, 5, 1, 1, 0,
        1, 4, 5, 1, 1],
       [0, 2, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 0, 5, 0, 0, 5, 5, 0, 4, 0, 0, 4, 4, 0, 1, 1, 1, 1, 1, 0,
        1, 1, 1, 1, 1],
       [0, 4, 0, 0, 0, 0, 4, 1, 1, 1, 1, 1, 0, 1, 0, 0, 1, 1, 0, 1, 0, 0, 1, 1, 0, 1, 1, 1, 1, 1, 0,
        1, 1, 1, 1, 1],
       [0, 1, 0, 0, 0, 0, 3, 1, 5, 4, 1, 1, 0, 1, 0, 0, 1, 1, 0, 1, 0, 0, 1, 1, 0, 1, 5, 4, 1, 1, 0,
        1, 5, 4, 1, 1]]⟩,
    ⟨1, [[0, 2, 2, 3, 5], [3, 0, 4, 2, 3], [3, 5, 0, 4, 1], [2, 3, 5, 0, 4],
         [4, 2, 1, 5, 0]],
      [[0, 3, 0, 0, 0, 0, 4, 1, 1, 1, 1, 1, 0, 4, 0, 0, 4, 4, 0, 5, 0, 0, 5, 5, 0, 1, 1, 1, 1, 1, 0,
        1, 1, 1, 1, 1],
       [0, 5, 0, 0, 0, 0, 2, 1, 5, 4, 1, 1, 0, 1, 0, 0, 1, 1, 0, 1, 0, 0, 1, 1, 0, 1, 5, 4, 1, 1, 0,
        1, 5, 4, 1, 1],
       [0, 2, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 0, 5, 0, 0, 5, 5, 0, 4, 0, 0, 4, 4, 0, 1, 1, 1, 1, 1, 0,
        1, 1, 1, 1, 1],
       [0, 4, 0, 0, 0, 0, 5, 1, 1, 1, 1, 1, 0, 1, 0, 0, 1, 1, 0, 1, 0, 0, 1, 1, 0, 1, 1, 1, 1, 1, 0,
        1, 1, 1, 1, 1],
       [0, 1, 0, 0, 0, 0, 3, 1, 4, 5, 1, 1, 0, 1, 0, 0, 1, 1, 0, 1, 0, 0, 1, 1, 0, 1, 4, 5, 1, 1, 0,
        1, 4, 5, 1, 1]]⟩]
  seeds := FastRef.words
    [0x2000000001, 0x400000020000000, 0x200000000100000]
  plans := [
    [[0, 0, 0, 1, 1], [0, 0, 0], [0, 3, 3], [0, 5, 5]], [[0, 0, 0, 2, 2], [0, 0, 0]],
    [[0, 0, 0, 3, 4], [0, 0, 0], [0, 3, 3]], [[0, 0, 0, 4, 3], [0, 0, 0], [0, 3, 3]],
    [[1, 0, 1, 1, 1], [0, 0, 0], [0, 3, 3], [0, 5, 5]], [[1, 0, 1, 1, 2], [0, 1, 1]],
    [[1, 0, 1, 1, 3], [0, 1, 1], [0, 3, 3]], [[1, 0, 1, 1, 4], [0, 1, 1], [0, 3, 3]],
    [[1, 0, 1, 2, 1], [0, 0, 0]], [[1, 0, 1, 2, 3], [3, 0, 1]], [[1, 0, 1, 2, 4], [1, 0, 1]],
    [[1, 0, 1, 3, 1], [0, 0, 0], [0, 3, 3]], [[1, 0, 1, 3, 2], [4, 0, 1]],
    [[1, 0, 1, 3, 3], [1, 0, 1]], [[1, 0, 1, 3, 4], [3, 0, 1]],
    [[1, 0, 1, 4, 1], [0, 0, 0], [0, 3, 3]], [[1, 0, 1, 4, 2], [1, 0, 1]],
    [[1, 0, 1, 4, 3], [4, 0, 1]], [[1, 0, 1, 4, 4], [6, 0, 1]],
    [[2, 3, 3, 1, 1], [0, 2, 2], [0, 3, 3]], [[2, 3, 3, 1, 3], [0, 1, 1], [0, 3, 3]],
    [[2, 3, 3, 1, 4], [0, 1, 1], [0, 3, 3]], [[2, 3, 3, 2, 3], [0, 0, 0]],
    [[2, 3, 3, 2, 4], [0, 0, 0]], [[2, 3, 3, 3, 1], [0, 0, 0], [0, 3, 3]],
    [[2, 3, 3, 3, 2], [0, 1, 1]], [[2, 3, 3, 3, 3], [0, 2, 2]],
    [[2, 3, 3, 4, 1], [0, 0, 0], [0, 3, 3]], [[2, 3, 3, 4, 2], [0, 1, 1]],
    [[2, 3, 3, 4, 4], [0, 2, 2]], [[3, 2, 2, 1, 1], [0, 2, 2], [0, 3, 3]],
    [[3, 2, 2, 1, 3], [0, 1, 1], [0, 3, 3]], [[3, 2, 2, 1, 4], [0, 1, 1], [0, 3, 3]],
    [[3, 2, 2, 2, 3], [0, 0, 0]], [[3, 2, 2, 2, 4], [0, 0, 0]],
    [[3, 2, 2, 3, 1], [0, 0, 0], [0, 3, 3]], [[3, 2, 2, 3, 2], [0, 1, 1]],
    [[3, 2, 2, 3, 3], [0, 2, 2]], [[3, 2, 2, 4, 1], [0, 0, 0], [0, 3, 3]],
    [[3, 2, 2, 4, 2], [0, 1, 1]], [[3, 2, 2, 4, 4], [0, 2, 2]],
    [[4, 0, 4, 1, 1], [0, 0, 0], [0, 3, 3], [0, 5, 5]], [[4, 0, 4, 1, 2], [0, 1, 1]],
    [[4, 0, 4, 1, 3], [0, 1, 1], [0, 3, 3]], [[4, 0, 4, 1, 4], [0, 1, 1], [0, 3, 3]],
    [[4, 0, 4, 2, 1], [0, 0, 0]], [[4, 0, 4, 3, 1], [0, 0, 0], [0, 3, 3]],
    [[4, 0, 4, 3, 3], [0, 1, 1], [4, 0, 3]], [[4, 0, 4, 3, 4], [0, 1, 1], [5, 0, 3]],
    [[4, 0, 4, 4, 1], [0, 0, 0], [0, 3, 3]], [[4, 0, 4, 4, 3], [0, 1, 1], [1, 0, 3]],
    [[4, 0, 4, 4, 4], [0, 1, 1], [2, 0, 3]], [[5, 0, 5, 1, 1], [0, 0, 0], [0, 3, 3], [0, 5, 5]],
    [[5, 0, 5, 1, 2], [0, 1, 1]], [[5, 0, 5, 1, 3], [0, 1, 1], [0, 3, 3]],
    [[5, 0, 5, 1, 4], [0, 1, 1], [0, 3, 3]], [[5, 0, 5, 2, 1], [0, 0, 0]],
    [[5, 0, 5, 3, 1], [0, 0, 0], [0, 3, 3]], [[5, 0, 5, 3, 3], [0, 1, 1], [4, 0, 3]],
    [[5, 0, 5, 3, 4], [0, 1, 1], [5, 0, 3]], [[5, 0, 5, 4, 1], [0, 0, 0], [0, 3, 3]],
    [[5, 0, 5, 4, 3], [0, 1, 1], [1, 0, 3]], [[5, 0, 5, 4, 4], [0, 1, 1], [2, 0, 3]]]

set_option Elab.async false

/-- The check of the patch 0 of `ra1176Patches`. -/
theorem ra1176_tile0 : ra1176Patches.checkTile 5 0 = true := by
  decide +kernel

/-- The check of the patch 1 of `ra1176Patches`. -/
theorem ra1176_tile1 : ra1176Patches.checkTile 5 1 = true := by
  decide +kernel

/-- The check of the patch 2 of `ra1176Patches`. -/
theorem ra1176_tile2 : ra1176Patches.checkTile 5 2 = true := by
  decide +kernel

/-- The check of the patch 3 of `ra1176Patches`. -/
theorem ra1176_tile3 : ra1176Patches.checkTile 5 3 = true := by
  decide +kernel

/-- The check of the patch 4 of `ra1176Patches`. -/
theorem ra1176_tile4 : ra1176Patches.checkTile 5 4 = true := by
  decide +kernel

/-- The check of the patch 5 of `ra1176Patches`. -/
theorem ra1176_tile5 : ra1176Patches.checkTile 5 5 = true := by
  decide +kernel

/-- The check of the patch 6 of `ra1176Patches`. -/
theorem ra1176_tile6 : ra1176Patches.checkTile 5 6 = true := by
  decide +kernel

/-- The check of the plans 0 to 15 of `ra1176Patches`. -/
theorem ra1176_plans0 : ra1176Patches.checkPlans 5 0 16 = true := by
  decide +kernel

/-- The check of the plans 16 to 31 of `ra1176Patches`. -/
theorem ra1176_plans1 : ra1176Patches.checkPlans 5 16 16 = true := by
  decide +kernel

/-- The check of the plans 32 to 47 of `ra1176Patches`. -/
theorem ra1176_plans2 : ra1176Patches.checkPlans 5 32 16 = true := by
  decide +kernel

/-- The check of the plans 48 to 62 of `ra1176Patches`. -/
theorem ra1176_plans3 : ra1176Patches.checkPlans 5 48 15 = true := by
  decide +kernel

/-- The algebra $1176_{1316}$ is representable: the certificate of patches `ra1176Patches` passes
its checks, which gives a representation on the natural numbers. -/
theorem representable_ra1176 : Representable (ComplexAlgebra ra1176) :=
  IntegralAtom.representable_of_patches ra1176Patches (by decide +kernel)
    (FastRef.allLt_succ ra1176_tile6 <|
      FastRef.allLt_succ ra1176_tile5 <|
      FastRef.allLt_succ ra1176_tile4 <|
      FastRef.allLt_succ ra1176_tile3 <|
      FastRef.allLt_succ ra1176_tile2 <|
      FastRef.allLt_succ ra1176_tile1 <|
      FastRef.allLt_succ ra1176_tile0 <|
      FastRef.allLt_zero)
    63 (by decide +kernel)
    (Patches.Data.checkPlan_batch ra1176_plans3 <|
      Patches.Data.checkPlan_batch ra1176_plans2 <|
      Patches.Data.checkPlan_batch ra1176_plans1 <|
      Patches.Data.checkPlan_batch ra1176_plans0 <|
      Patches.Data.checkPlan_zero)
    (by decide +kernel)

end RACatalog.S2N1
