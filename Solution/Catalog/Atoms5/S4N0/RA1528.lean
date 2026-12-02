/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Catalog.Atoms5.S4N0.RA1528
public import Solution.Theory.Distinct
public import Solution.Theory.Patches

/-!
# The integral relation algebra $1528_{3013}$ is representable
-/

@[expose] public section

namespace RACatalog.S4N0

open Cslib.RelationAlgebra IntegralAtom

/-- The mask of the cycles of `ra1528`, which is the least labelling of its isomorphism
class. -/
theorem mask_ra1528 :
    IsoClass.HasLeastMask (s := 4) (n := 0)
      [31, 62, 93, 124, 37, 56, 43, 81, 49, 106, 68, 87, 74, 112, 99, 118, 38, 39, 44, 69]
      ⟦⟨_, (inferInstance : LawfulAtomStructure ra1528)⟩⟧ 0x1d959d091dde459dff11def7c5041041 :=
  ⟨⟨_, _, rfl, by decide +kernel⟩, by decide +kernel⟩

/-- The certificate of patches of $1528_{3013}$: patches of at most 3 points attached to the pair of
the cycle, found by the search `patches 3`. The fine atoms are the atoms of the algebra. The
patches, attached to networks of fine atoms that keep the demands of `witnessed` witnessed, witness
every cycle by the plans. -/
noncomputable def ra1528Patches : Patches.Data where
  m := 5
  conv := [0, 1, 2, 3, 4]
  cycles := FastRef.words
    [0xff11def7c5041041, 0x1d959d091dde459d]
  proj := [0, 1, 2, 3, 4]
  witnessed := FastRef.words
    [0x0, 0x1000000000000000]
  tiles := [
    ⟨0, [[0]],
      [[1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 2]]⟩,
    ⟨0, [[0]],
      [[2, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 2]]⟩,
    ⟨0, [[0]],
      [[3, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 4]]⟩,
    ⟨0, [[0, 4], [4, 0]],
      [[4, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 2],
       [4, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 2]]⟩,
    ⟨1, [[0]],
      [[0, 1, 0, 0, 0, 1, 1, 1, 1, 1, 0, 1, 1, 1, 1, 0, 1, 1, 1, 3, 0, 2, 1, 1, 0]]⟩,
    ⟨1, [[0]],
      [[0, 1, 0, 0, 0, 2, 1, 1, 1, 1, 0, 1, 1, 1, 1, 0, 1, 1, 1, 1, 0, 2, 1, 1, 0]]⟩,
    ⟨1, [[0]],
      [[0, 1, 0, 0, 0, 3, 1, 1, 1, 1, 0, 1, 1, 1, 1, 0, 1, 1, 1, 1, 0, 2, 1, 1, 0]]⟩,
    ⟨1, [[0]],
      [[0, 2, 0, 0, 0, 1, 1, 1, 1, 1, 0, 1, 1, 1, 1, 0, 1, 1, 1, 1, 0, 2, 1, 1, 0]]⟩,
    ⟨1, [[0]],
      [[0, 2, 0, 0, 0, 2, 1, 1, 1, 1, 0, 1, 1, 1, 1, 0, 1, 1, 1, 1, 0, 2, 1, 1, 0]]⟩,
    ⟨1, [[0]],
      [[0, 2, 0, 0, 0, 3, 1, 1, 1, 1, 0, 1, 1, 1, 1, 0, 1, 1, 1, 1, 0, 2, 1, 1, 0]]⟩,
    ⟨1, [[0]],
      [[0, 3, 0, 0, 0, 1, 1, 1, 1, 1, 0, 1, 1, 1, 1, 0, 1, 1, 1, 1, 0, 1, 1, 1, 0]]⟩,
    ⟨1, [[0]],
      [[0, 3, 0, 0, 0, 2, 1, 1, 1, 1, 0, 1, 1, 1, 1, 0, 1, 1, 1, 1, 0, 1, 1, 1, 0]]⟩,
    ⟨1, [[0]],
      [[0, 3, 0, 0, 0, 3, 1, 1, 1, 1, 0, 1, 1, 1, 1, 0, 1, 1, 1, 1, 0, 1, 1, 1, 0]]⟩,
    ⟨1, [[0, 4], [4, 0]],
      [[0, 1, 0, 0, 0, 4, 1, 1, 1, 2, 0, 1, 1, 1, 2, 0, 1, 1, 1, 2, 0, 1, 1, 1, 0],
       [0, 1, 0, 0, 0, 4, 1, 1, 1, 2, 0, 1, 1, 1, 2, 0, 1, 1, 1, 2, 0, 2, 2, 1, 0]]⟩,
    ⟨1, [[0, 4], [4, 0]],
      [[0, 2, 0, 0, 0, 4, 1, 1, 1, 2, 0, 1, 1, 1, 2, 0, 1, 1, 1, 2, 0, 1, 1, 1, 0],
       [0, 1, 0, 0, 0, 4, 1, 1, 1, 2, 0, 1, 1, 1, 2, 0, 1, 1, 1, 2, 0, 2, 2, 1, 0]]⟩,
    ⟨1, [[0, 4], [4, 0]],
      [[0, 3, 0, 0, 0, 4, 1, 1, 1, 2, 0, 1, 1, 1, 2, 0, 1, 1, 1, 2, 0, 1, 1, 1, 0],
       [0, 1, 0, 0, 0, 4, 1, 1, 1, 2, 0, 1, 1, 1, 2, 0, 1, 1, 1, 2, 0, 2, 2, 1, 0]]⟩,
    ⟨1, [[0, 4], [4, 0]],
      [[0, 4, 0, 0, 0, 1, 1, 1, 1, 2, 0, 1, 1, 1, 2, 0, 1, 1, 1, 1, 0, 2, 2, 2, 0],
       [0, 4, 0, 0, 0, 1, 1, 1, 1, 2, 0, 1, 1, 1, 2, 0, 1, 1, 1, 1, 0, 2, 2, 2, 0]]⟩,
    ⟨1, [[0, 4], [4, 0]],
      [[0, 4, 0, 0, 0, 2, 1, 1, 1, 2, 0, 1, 1, 1, 2, 0, 1, 1, 1, 1, 0, 2, 2, 2, 0],
       [0, 4, 0, 0, 0, 1, 1, 1, 1, 2, 0, 1, 1, 1, 2, 0, 1, 1, 1, 1, 0, 2, 2, 2, 0]]⟩,
    ⟨1, [[0, 4], [4, 0]],
      [[0, 4, 0, 0, 0, 3, 1, 1, 1, 1, 0, 1, 1, 1, 1, 0, 1, 1, 1, 1, 0, 2, 2, 2, 0],
       [0, 4, 0, 0, 0, 1, 1, 1, 1, 2, 0, 1, 1, 1, 2, 0, 1, 1, 1, 1, 0, 2, 2, 2, 0]]⟩,
    ⟨2, [[0]],
      [[0, 0, 1, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 1, 3, 2, 0, 0, 1, 1, 0, 1]]⟩,
    ⟨2, [[0]],
      [[0, 0, 1, 0, 0, 0, 1, 1, 1, 1, 2, 1, 1, 1, 1, 0, 1, 3, 2, 0, 0, 1, 1, 0, 1]]⟩,
    ⟨2, [[0]],
      [[0, 0, 1, 0, 0, 0, 1, 1, 1, 1, 3, 1, 1, 1, 1, 0, 1, 3, 2, 0, 0, 1, 1, 0, 1]]⟩,
    ⟨2, [[0]],
      [[0, 0, 2, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 1, 3, 2, 0, 0, 1, 1, 0, 1]]⟩,
    ⟨2, [[0]],
      [[0, 0, 2, 0, 0, 0, 1, 1, 1, 1, 2, 1, 1, 1, 1, 0, 1, 3, 2, 0, 0, 1, 1, 0, 1]]⟩,
    ⟨2, [[0]],
      [[0, 0, 2, 0, 0, 0, 1, 1, 1, 1, 3, 1, 1, 1, 1, 0, 1, 3, 2, 0, 0, 1, 1, 0, 1]]⟩,
    ⟨2, [[0]],
      [[0, 0, 3, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 1, 1, 2, 0, 0, 1, 1, 0, 1]]⟩,
    ⟨2, [[0]],
      [[0, 0, 3, 0, 0, 0, 1, 1, 1, 1, 2, 1, 1, 1, 1, 0, 1, 1, 2, 0, 0, 1, 1, 0, 1]]⟩,
    ⟨2, [[0]],
      [[0, 0, 3, 0, 0, 0, 1, 1, 1, 1, 3, 1, 1, 1, 1, 0, 1, 1, 2, 0, 0, 1, 1, 0, 1]]⟩,
    ⟨2, [[0, 4], [4, 0]],
      [[0, 0, 1, 0, 0, 0, 1, 1, 1, 2, 4, 1, 1, 1, 2, 0, 1, 1, 1, 0, 0, 1, 1, 0, 2],
       [0, 0, 1, 0, 0, 0, 1, 1, 1, 2, 4, 1, 1, 1, 2, 0, 1, 1, 1, 0, 0, 2, 2, 0, 2]]⟩,
    ⟨2, [[0, 4], [4, 0]],
      [[0, 0, 2, 0, 0, 0, 1, 1, 1, 2, 4, 1, 1, 1, 2, 0, 1, 1, 1, 0, 0, 1, 1, 0, 2],
       [0, 0, 1, 0, 0, 0, 1, 1, 1, 2, 4, 1, 1, 1, 2, 0, 1, 1, 1, 0, 0, 2, 2, 0, 2]]⟩,
    ⟨2, [[0, 4], [4, 0]],
      [[0, 0, 4, 0, 0, 0, 1, 1, 1, 2, 1, 1, 1, 1, 2, 0, 1, 1, 1, 0, 0, 2, 2, 0, 2],
       [0, 0, 4, 0, 0, 0, 1, 1, 1, 2, 1, 1, 1, 1, 2, 0, 1, 1, 1, 0, 0, 2, 2, 0, 2]]⟩,
    ⟨2, [[0, 4], [4, 0]],
      [[0, 0, 4, 0, 0, 0, 1, 1, 1, 2, 2, 1, 1, 1, 2, 0, 1, 1, 1, 0, 0, 2, 2, 0, 2],
       [0, 0, 4, 0, 0, 0, 1, 1, 1, 2, 1, 1, 1, 1, 2, 0, 1, 1, 1, 0, 0, 2, 2, 0, 2]]⟩,
    ⟨2, [[0, 4], [4, 0]],
      [[0, 0, 4, 0, 0, 0, 1, 1, 1, 2, 4, 1, 1, 1, 2, 0, 1, 1, 1, 0, 0, 2, 2, 0, 2],
       [0, 0, 4, 0, 0, 0, 1, 1, 1, 2, 4, 1, 1, 1, 2, 0, 1, 1, 1, 0, 0, 2, 2, 0, 2]]⟩,
    ⟨3, [[0]],
      [[0, 0, 0, 1, 0, 0, 1, 1, 1, 1, 0, 1, 1, 1, 0, 1, 2, 3, 0, 0, 0, 1, 0, 0, 1]]⟩,
    ⟨3, [[0]],
      [[0, 0, 0, 1, 0, 0, 1, 1, 1, 1, 0, 1, 1, 1, 0, 2, 2, 3, 0, 0, 0, 1, 0, 0, 1]]⟩,
    ⟨3, [[0]],
      [[0, 0, 0, 1, 0, 0, 1, 1, 1, 1, 0, 1, 1, 1, 0, 3, 2, 3, 0, 0, 0, 1, 0, 0, 1]]⟩,
    ⟨3, [[0]],
      [[0, 0, 0, 2, 0, 0, 1, 1, 1, 1, 0, 1, 1, 1, 0, 1, 2, 3, 0, 0, 0, 1, 0, 0, 1]]⟩,
    ⟨3, [[0]],
      [[0, 0, 0, 2, 0, 0, 1, 1, 1, 1, 0, 1, 1, 1, 0, 2, 2, 3, 0, 0, 0, 1, 0, 0, 1]]⟩,
    ⟨3, [[0]],
      [[0, 0, 0, 2, 0, 0, 1, 1, 1, 1, 0, 1, 1, 1, 0, 3, 2, 3, 0, 0, 0, 1, 0, 0, 1]]⟩,
    ⟨3, [[0]],
      [[0, 0, 0, 3, 0, 0, 1, 1, 1, 1, 0, 1, 1, 1, 0, 1, 2, 1, 0, 0, 0, 1, 0, 0, 1]]⟩,
    ⟨3, [[0]],
      [[0, 0, 0, 3, 0, 0, 1, 1, 1, 1, 0, 1, 1, 1, 0, 2, 2, 1, 0, 0, 0, 1, 0, 0, 1]]⟩,
    ⟨3, [[0, 4], [4, 0]],
      [[0, 0, 0, 1, 0, 0, 1, 1, 1, 2, 0, 1, 1, 1, 0, 4, 1, 1, 0, 0, 0, 1, 0, 0, 2],
       [0, 0, 0, 1, 0, 0, 1, 1, 1, 2, 0, 1, 1, 1, 0, 4, 1, 1, 0, 0, 0, 2, 0, 0, 2]]⟩,
    ⟨3, [[0, 4], [4, 0]],
      [[0, 0, 0, 4, 0, 0, 1, 1, 1, 2, 0, 1, 1, 1, 0, 1, 1, 1, 0, 0, 0, 2, 0, 0, 2],
       [0, 0, 0, 4, 0, 0, 1, 1, 1, 2, 0, 1, 1, 1, 0, 1, 1, 1, 0, 0, 0, 2, 0, 0, 2]]⟩,
    ⟨3, [[0, 4], [4, 0]],
      [[0, 0, 0, 4, 0, 0, 1, 1, 1, 2, 0, 1, 1, 1, 0, 4, 1, 1, 0, 0, 0, 2, 0, 0, 2],
       [0, 0, 0, 4, 0, 0, 1, 1, 1, 2, 0, 1, 1, 1, 0, 4, 1, 1, 0, 0, 0, 2, 0, 0, 2]]⟩,
    ⟨4, [[0]],
      [[0, 0, 0, 0, 1, 0, 1, 1, 1, 0, 0, 1, 1, 0, 1, 0, 1, 0, 0, 1, 1, 0, 2, 3, 1]]⟩,
    ⟨4, [[0]],
      [[0, 0, 0, 0, 1, 0, 1, 1, 1, 0, 0, 1, 1, 0, 1, 0, 1, 0, 0, 1, 2, 0, 2, 3, 1]]⟩,
    ⟨4, [[0]],
      [[0, 0, 0, 0, 1, 0, 1, 1, 1, 0, 0, 1, 1, 0, 1, 0, 1, 0, 0, 1, 3, 0, 2, 1, 1]]⟩,
    ⟨4, [[0]],
      [[0, 0, 0, 0, 2, 0, 1, 1, 1, 0, 0, 1, 1, 0, 1, 0, 1, 0, 0, 1, 1, 0, 2, 1, 1]]⟩,
    ⟨4, [[0]],
      [[0, 0, 0, 0, 2, 0, 1, 1, 1, 0, 0, 1, 1, 0, 1, 0, 1, 0, 0, 1, 2, 0, 2, 1, 1]]⟩,
    ⟨4, [[0]],
      [[0, 0, 0, 0, 2, 0, 1, 1, 1, 0, 0, 2, 2, 0, 2, 0, 3, 0, 0, 3, 4, 0, 4, 4, 4]]⟩,
    ⟨4, [[0]],
      [[0, 0, 0, 0, 3, 0, 1, 1, 1, 0, 0, 2, 2, 0, 2, 0, 1, 0, 0, 1, 1, 0, 1, 1, 1]]⟩,
    ⟨4, [[0]],
      [[0, 0, 0, 0, 3, 0, 1, 1, 1, 0, 0, 2, 2, 0, 2, 0, 2, 0, 0, 2, 4, 0, 4, 4, 4]]⟩,
    ⟨4, [[0]],
      [[0, 0, 0, 0, 4, 0, 1, 2, 2, 0, 0, 1, 2, 0, 4, 0, 1, 0, 0, 4, 2, 0, 2, 2, 4]]⟩,
    ⟨4, [[0]],
      [[0, 0, 0, 0, 4, 0, 1, 2, 2, 0, 0, 1, 2, 0, 4, 0, 1, 0, 0, 4, 3, 0, 2, 2, 4]]⟩]
  seeds := FastRef.words
    [0x10000004000001, 0x10000004000]
  plans := [
    [[0, 0, 0, 1, 1], [0, 0, 1]], [[0, 0, 0, 2, 2], [1, 0, 1]], [[0, 0, 0, 3, 3], [2, 0, 1]],
    [[0, 0, 0, 4, 4], [3, 0, 1]], [[1, 0, 1, 1, 1], [4, 0, 1]], [[1, 0, 1, 1, 2], [5, 0, 1]],
    [[1, 0, 1, 1, 3], [6, 0, 1]], [[1, 0, 1, 2, 1], [7, 0, 1]], [[1, 0, 1, 2, 2], [8, 0, 1]],
    [[1, 0, 1, 2, 3], [9, 0, 1]], [[1, 0, 1, 3, 1], [10, 0, 1]], [[1, 0, 1, 3, 2], [11, 0, 1]],
    [[1, 0, 1, 3, 3], [12, 0, 1]], [[1, 0, 1, 1, 4], [13, 0, 1]], [[1, 0, 1, 2, 4], [14, 0, 1]],
    [[1, 0, 1, 3, 4], [15, 0, 1]], [[1, 0, 1, 4, 1], [16, 0, 1]], [[1, 0, 1, 4, 2], [17, 0, 1]],
    [[1, 0, 1, 4, 3], [18, 0, 1]], [[2, 0, 2, 1, 1], [19, 0, 1]], [[2, 0, 2, 1, 2], [20, 0, 1]],
    [[2, 0, 2, 1, 3], [21, 0, 1]], [[2, 0, 2, 2, 1], [22, 0, 1]], [[2, 0, 2, 2, 2], [23, 0, 1]],
    [[2, 0, 2, 2, 3], [24, 0, 1]], [[2, 0, 2, 3, 1], [25, 0, 1]], [[2, 0, 2, 3, 2], [26, 0, 1]],
    [[2, 0, 2, 3, 3], [27, 0, 1]], [[2, 0, 2, 1, 4], [28, 0, 1]], [[2, 0, 2, 2, 4], [29, 0, 1]],
    [[2, 0, 2, 4, 1], [30, 0, 1]], [[2, 0, 2, 4, 2], [31, 0, 1]], [[2, 0, 2, 4, 4], [32, 0, 1]],
    [[3, 0, 3, 1, 1], [33, 0, 1]], [[3, 0, 3, 1, 2], [34, 0, 1]], [[3, 0, 3, 1, 3], [35, 0, 1]],
    [[3, 0, 3, 2, 1], [36, 0, 1]], [[3, 0, 3, 2, 2], [37, 0, 1]], [[3, 0, 3, 2, 3], [38, 0, 1]],
    [[3, 0, 3, 3, 1], [39, 0, 1]], [[3, 0, 3, 3, 2], [40, 0, 1]], [[3, 0, 3, 1, 4], [41, 0, 1]],
    [[3, 0, 3, 4, 1], [42, 0, 1]], [[3, 0, 3, 4, 4], [43, 0, 1]], [[4, 0, 4, 1, 1], [44, 0, 1]],
    [[4, 0, 4, 1, 2], [45, 0, 1]], [[4, 0, 4, 1, 3], [46, 0, 1]], [[4, 0, 4, 2, 1], [47, 0, 1]],
    [[4, 0, 4, 2, 2], [48, 0, 1]], [[4, 0, 4, 2, 4], [49, 0, 1]], [[4, 0, 4, 3, 1], [50, 0, 1]],
    [[4, 0, 4, 3, 4], [51, 0, 1]], [[4, 0, 4, 4, 2], [52, 0, 1]], [[4, 0, 4, 4, 3], [53, 0, 1]]]

set_option Elab.async false

/-- The check of the patch 0 of `ra1528Patches`. -/
theorem ra1528_tile0 : ra1528Patches.checkTile 5 0 = true := by
  decide +kernel

/-- The check of the patch 1 of `ra1528Patches`. -/
theorem ra1528_tile1 : ra1528Patches.checkTile 5 1 = true := by
  decide +kernel

/-- The check of the patch 2 of `ra1528Patches`. -/
theorem ra1528_tile2 : ra1528Patches.checkTile 5 2 = true := by
  decide +kernel

/-- The check of the patch 3 of `ra1528Patches`. -/
theorem ra1528_tile3 : ra1528Patches.checkTile 5 3 = true := by
  decide +kernel

/-- The check of the patch 4 of `ra1528Patches`. -/
theorem ra1528_tile4 : ra1528Patches.checkTile 5 4 = true := by
  decide +kernel

/-- The check of the patch 5 of `ra1528Patches`. -/
theorem ra1528_tile5 : ra1528Patches.checkTile 5 5 = true := by
  decide +kernel

/-- The check of the patch 6 of `ra1528Patches`. -/
theorem ra1528_tile6 : ra1528Patches.checkTile 5 6 = true := by
  decide +kernel

/-- The check of the patch 7 of `ra1528Patches`. -/
theorem ra1528_tile7 : ra1528Patches.checkTile 5 7 = true := by
  decide +kernel

/-- The check of the patch 8 of `ra1528Patches`. -/
theorem ra1528_tile8 : ra1528Patches.checkTile 5 8 = true := by
  decide +kernel

/-- The check of the patch 9 of `ra1528Patches`. -/
theorem ra1528_tile9 : ra1528Patches.checkTile 5 9 = true := by
  decide +kernel

/-- The check of the patch 10 of `ra1528Patches`. -/
theorem ra1528_tile10 : ra1528Patches.checkTile 5 10 = true := by
  decide +kernel

/-- The check of the patch 11 of `ra1528Patches`. -/
theorem ra1528_tile11 : ra1528Patches.checkTile 5 11 = true := by
  decide +kernel

/-- The check of the patch 12 of `ra1528Patches`. -/
theorem ra1528_tile12 : ra1528Patches.checkTile 5 12 = true := by
  decide +kernel

/-- The check of the patch 13 of `ra1528Patches`. -/
theorem ra1528_tile13 : ra1528Patches.checkTile 5 13 = true := by
  decide +kernel

/-- The check of the patch 14 of `ra1528Patches`. -/
theorem ra1528_tile14 : ra1528Patches.checkTile 5 14 = true := by
  decide +kernel

/-- The check of the patch 15 of `ra1528Patches`. -/
theorem ra1528_tile15 : ra1528Patches.checkTile 5 15 = true := by
  decide +kernel

/-- The check of the patch 16 of `ra1528Patches`. -/
theorem ra1528_tile16 : ra1528Patches.checkTile 5 16 = true := by
  decide +kernel

/-- The check of the patch 17 of `ra1528Patches`. -/
theorem ra1528_tile17 : ra1528Patches.checkTile 5 17 = true := by
  decide +kernel

/-- The check of the patch 18 of `ra1528Patches`. -/
theorem ra1528_tile18 : ra1528Patches.checkTile 5 18 = true := by
  decide +kernel

/-- The check of the patch 19 of `ra1528Patches`. -/
theorem ra1528_tile19 : ra1528Patches.checkTile 5 19 = true := by
  decide +kernel

/-- The check of the patch 20 of `ra1528Patches`. -/
theorem ra1528_tile20 : ra1528Patches.checkTile 5 20 = true := by
  decide +kernel

/-- The check of the patch 21 of `ra1528Patches`. -/
theorem ra1528_tile21 : ra1528Patches.checkTile 5 21 = true := by
  decide +kernel

/-- The check of the patch 22 of `ra1528Patches`. -/
theorem ra1528_tile22 : ra1528Patches.checkTile 5 22 = true := by
  decide +kernel

/-- The check of the patch 23 of `ra1528Patches`. -/
theorem ra1528_tile23 : ra1528Patches.checkTile 5 23 = true := by
  decide +kernel

/-- The check of the patch 24 of `ra1528Patches`. -/
theorem ra1528_tile24 : ra1528Patches.checkTile 5 24 = true := by
  decide +kernel

/-- The check of the patch 25 of `ra1528Patches`. -/
theorem ra1528_tile25 : ra1528Patches.checkTile 5 25 = true := by
  decide +kernel

/-- The check of the patch 26 of `ra1528Patches`. -/
theorem ra1528_tile26 : ra1528Patches.checkTile 5 26 = true := by
  decide +kernel

/-- The check of the patch 27 of `ra1528Patches`. -/
theorem ra1528_tile27 : ra1528Patches.checkTile 5 27 = true := by
  decide +kernel

/-- The check of the patch 28 of `ra1528Patches`. -/
theorem ra1528_tile28 : ra1528Patches.checkTile 5 28 = true := by
  decide +kernel

/-- The check of the patch 29 of `ra1528Patches`. -/
theorem ra1528_tile29 : ra1528Patches.checkTile 5 29 = true := by
  decide +kernel

/-- The check of the patch 30 of `ra1528Patches`. -/
theorem ra1528_tile30 : ra1528Patches.checkTile 5 30 = true := by
  decide +kernel

/-- The check of the patch 31 of `ra1528Patches`. -/
theorem ra1528_tile31 : ra1528Patches.checkTile 5 31 = true := by
  decide +kernel

/-- The check of the patch 32 of `ra1528Patches`. -/
theorem ra1528_tile32 : ra1528Patches.checkTile 5 32 = true := by
  decide +kernel

/-- The check of the patch 33 of `ra1528Patches`. -/
theorem ra1528_tile33 : ra1528Patches.checkTile 5 33 = true := by
  decide +kernel

/-- The check of the patch 34 of `ra1528Patches`. -/
theorem ra1528_tile34 : ra1528Patches.checkTile 5 34 = true := by
  decide +kernel

/-- The check of the patch 35 of `ra1528Patches`. -/
theorem ra1528_tile35 : ra1528Patches.checkTile 5 35 = true := by
  decide +kernel

/-- The check of the patch 36 of `ra1528Patches`. -/
theorem ra1528_tile36 : ra1528Patches.checkTile 5 36 = true := by
  decide +kernel

/-- The check of the patch 37 of `ra1528Patches`. -/
theorem ra1528_tile37 : ra1528Patches.checkTile 5 37 = true := by
  decide +kernel

/-- The check of the patch 38 of `ra1528Patches`. -/
theorem ra1528_tile38 : ra1528Patches.checkTile 5 38 = true := by
  decide +kernel

/-- The check of the patch 39 of `ra1528Patches`. -/
theorem ra1528_tile39 : ra1528Patches.checkTile 5 39 = true := by
  decide +kernel

/-- The check of the patch 40 of `ra1528Patches`. -/
theorem ra1528_tile40 : ra1528Patches.checkTile 5 40 = true := by
  decide +kernel

/-- The check of the patch 41 of `ra1528Patches`. -/
theorem ra1528_tile41 : ra1528Patches.checkTile 5 41 = true := by
  decide +kernel

/-- The check of the patch 42 of `ra1528Patches`. -/
theorem ra1528_tile42 : ra1528Patches.checkTile 5 42 = true := by
  decide +kernel

/-- The check of the patch 43 of `ra1528Patches`. -/
theorem ra1528_tile43 : ra1528Patches.checkTile 5 43 = true := by
  decide +kernel

/-- The check of the patch 44 of `ra1528Patches`. -/
theorem ra1528_tile44 : ra1528Patches.checkTile 5 44 = true := by
  decide +kernel

/-- The check of the patch 45 of `ra1528Patches`. -/
theorem ra1528_tile45 : ra1528Patches.checkTile 5 45 = true := by
  decide +kernel

/-- The check of the patch 46 of `ra1528Patches`. -/
theorem ra1528_tile46 : ra1528Patches.checkTile 5 46 = true := by
  decide +kernel

/-- The check of the patch 47 of `ra1528Patches`. -/
theorem ra1528_tile47 : ra1528Patches.checkTile 5 47 = true := by
  decide +kernel

/-- The check of the patch 48 of `ra1528Patches`. -/
theorem ra1528_tile48 : ra1528Patches.checkTile 5 48 = true := by
  decide +kernel

/-- The check of the patch 49 of `ra1528Patches`. -/
theorem ra1528_tile49 : ra1528Patches.checkTile 5 49 = true := by
  decide +kernel

/-- The check of the patch 50 of `ra1528Patches`. -/
theorem ra1528_tile50 : ra1528Patches.checkTile 5 50 = true := by
  decide +kernel

/-- The check of the patch 51 of `ra1528Patches`. -/
theorem ra1528_tile51 : ra1528Patches.checkTile 5 51 = true := by
  decide +kernel

/-- The check of the patch 52 of `ra1528Patches`. -/
theorem ra1528_tile52 : ra1528Patches.checkTile 5 52 = true := by
  decide +kernel

/-- The check of the patch 53 of `ra1528Patches`. -/
theorem ra1528_tile53 : ra1528Patches.checkTile 5 53 = true := by
  decide +kernel

/-- The check of the plans 0 to 15 of `ra1528Patches`. -/
theorem ra1528_plans0 : ra1528Patches.checkPlans 5 0 16 = true := by
  decide +kernel

/-- The check of the plans 16 to 31 of `ra1528Patches`. -/
theorem ra1528_plans1 : ra1528Patches.checkPlans 5 16 16 = true := by
  decide +kernel

/-- The check of the plans 32 to 47 of `ra1528Patches`. -/
theorem ra1528_plans2 : ra1528Patches.checkPlans 5 32 16 = true := by
  decide +kernel

/-- The check of the plans 48 to 53 of `ra1528Patches`. -/
theorem ra1528_plans3 : ra1528Patches.checkPlans 5 48 6 = true := by
  decide +kernel

/-- The algebra $1528_{3013}$ is representable: the certificate of patches `ra1528Patches` passes
its checks, which gives a representation on the natural numbers. -/
theorem representable_ra1528 : Representable (ComplexAlgebra ra1528) :=
  IntegralAtom.representable_of_patches ra1528Patches (by decide +kernel)
    (FastRef.allLt_succ ra1528_tile53 <|
      FastRef.allLt_succ ra1528_tile52 <|
      FastRef.allLt_succ ra1528_tile51 <|
      FastRef.allLt_succ ra1528_tile50 <|
      FastRef.allLt_succ ra1528_tile49 <|
      FastRef.allLt_succ ra1528_tile48 <|
      FastRef.allLt_succ ra1528_tile47 <|
      FastRef.allLt_succ ra1528_tile46 <|
      FastRef.allLt_succ ra1528_tile45 <|
      FastRef.allLt_succ ra1528_tile44 <|
      FastRef.allLt_succ ra1528_tile43 <|
      FastRef.allLt_succ ra1528_tile42 <|
      FastRef.allLt_succ ra1528_tile41 <|
      FastRef.allLt_succ ra1528_tile40 <|
      FastRef.allLt_succ ra1528_tile39 <|
      FastRef.allLt_succ ra1528_tile38 <|
      FastRef.allLt_succ ra1528_tile37 <|
      FastRef.allLt_succ ra1528_tile36 <|
      FastRef.allLt_succ ra1528_tile35 <|
      FastRef.allLt_succ ra1528_tile34 <|
      FastRef.allLt_succ ra1528_tile33 <|
      FastRef.allLt_succ ra1528_tile32 <|
      FastRef.allLt_succ ra1528_tile31 <|
      FastRef.allLt_succ ra1528_tile30 <|
      FastRef.allLt_succ ra1528_tile29 <|
      FastRef.allLt_succ ra1528_tile28 <|
      FastRef.allLt_succ ra1528_tile27 <|
      FastRef.allLt_succ ra1528_tile26 <|
      FastRef.allLt_succ ra1528_tile25 <|
      FastRef.allLt_succ ra1528_tile24 <|
      FastRef.allLt_succ ra1528_tile23 <|
      FastRef.allLt_succ ra1528_tile22 <|
      FastRef.allLt_succ ra1528_tile21 <|
      FastRef.allLt_succ ra1528_tile20 <|
      FastRef.allLt_succ ra1528_tile19 <|
      FastRef.allLt_succ ra1528_tile18 <|
      FastRef.allLt_succ ra1528_tile17 <|
      FastRef.allLt_succ ra1528_tile16 <|
      FastRef.allLt_succ ra1528_tile15 <|
      FastRef.allLt_succ ra1528_tile14 <|
      FastRef.allLt_succ ra1528_tile13 <|
      FastRef.allLt_succ ra1528_tile12 <|
      FastRef.allLt_succ ra1528_tile11 <|
      FastRef.allLt_succ ra1528_tile10 <|
      FastRef.allLt_succ ra1528_tile9 <|
      FastRef.allLt_succ ra1528_tile8 <|
      FastRef.allLt_succ ra1528_tile7 <|
      FastRef.allLt_succ ra1528_tile6 <|
      FastRef.allLt_succ ra1528_tile5 <|
      FastRef.allLt_succ ra1528_tile4 <|
      FastRef.allLt_succ ra1528_tile3 <|
      FastRef.allLt_succ ra1528_tile2 <|
      FastRef.allLt_succ ra1528_tile1 <|
      FastRef.allLt_succ ra1528_tile0 <|
      FastRef.allLt_zero)
    54 (by decide +kernel)
    (Patches.Data.checkPlan_batch ra1528_plans3 <|
      Patches.Data.checkPlan_batch ra1528_plans2 <|
      Patches.Data.checkPlan_batch ra1528_plans1 <|
      Patches.Data.checkPlan_batch ra1528_plans0 <|
      Patches.Data.checkPlan_zero)
    (by decide +kernel)

end RACatalog.S4N0
