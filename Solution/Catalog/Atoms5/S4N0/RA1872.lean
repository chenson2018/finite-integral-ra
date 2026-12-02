/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Catalog.Atoms5.S4N0.RA1872
public import Solution.Theory.Distinct
public import Solution.Theory.Patches

/-!
# The integral relation algebra $1872_{3013}$ is representable
-/

@[expose] public section

namespace RACatalog.S4N0

open Cslib.RelationAlgebra IntegralAtom

/-- The mask of the cycles of `ra1872`, which is the least labelling of its isomorphism
class. -/
theorem mask_ra1872 :
    IsoClass.HasLeastMask (s := 4) (n := 0)
      [31, 62, 93, 124, 37, 56, 43, 81, 49, 106, 68, 87, 74, 112, 99, 118, 38, 39, 44, 69]
      ⟦⟨_, (inferInstance : LawfulAtomStructure ra1872)⟩⟧ 0xdd59d0d75d6459dff11d6f7c5041041 :=
  ⟨⟨_, _, rfl, by decide +kernel⟩, by decide +kernel⟩

/-- The certificate of patches of $1872_{3013}$: two eight-point cyclic lines joined at a new
midpoint, from the patch-library search of another agent. The fine atoms are the atoms of the
algebra. The patches, attached to networks of fine atoms that keep the demands of `witnessed`
witnessed, witness every cycle by the plans. -/
noncomputable def ra1872Patches : Patches.Data where
  m := 5
  conv := [0, 1, 2, 3, 4]
  cycles := FastRef.words
    [0xff11d6f7c5041041, 0xdd59d0d75d6459d]
  proj := [0, 1, 2, 3, 4]
  witnessed := FastRef.words
    [0x0, 0x8c0000c60000000]
  tiles := [
    ⟨0, [[0]],
      [[1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1]]⟩,
    ⟨0, [[0]],
      [[2, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1]]⟩,
    ⟨0, [[0, 3, 3, 4, 4, 4, 3], [3, 0, 3, 3, 4, 4, 4], [3, 3, 0, 3, 3, 4, 4],
         [4, 3, 3, 0, 3, 3, 4], [4, 4, 3, 3, 0, 3, 3], [4, 4, 4, 3, 3, 0, 3],
         [3, 4, 4, 4, 3, 3, 0]],
      [[3, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 1],
       [3, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 1],
       [4, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 2],
       [4, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 2],
       [4, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 2],
       [3, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 1],
       [3, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 1]]⟩,
    ⟨1, [[0]],
      [[0, 1, 0, 0, 0, 1, 1, 1, 1, 1, 0, 1, 1, 1, 1, 0, 1, 1, 0, 1, 0, 1, 1, 1, 0]]⟩,
    ⟨1, [[0]],
      [[0, 1, 0, 0, 0, 2, 1, 1, 1, 1, 0, 1, 1, 1, 1, 0, 1, 1, 0, 1, 0, 1, 1, 1, 0]]⟩,
    ⟨1, [[0]],
      [[0, 2, 0, 0, 0, 2, 1, 1, 1, 1, 0, 1, 1, 1, 1, 0, 1, 1, 0, 1, 0, 1, 1, 1, 0]]⟩,
    ⟨1, [[0, 3, 3, 4, 4, 4, 3, 3, 3, 3, 3, 4, 4],
         [3, 0, 3, 3, 4, 4, 4, 2, 2, 2, 2, 1, 1],
         [3, 3, 0, 3, 3, 4, 4, 2, 2, 2, 2, 1, 1],
         [4, 3, 3, 0, 3, 3, 4, 1, 1, 1, 1, 2, 2],
         [4, 4, 3, 3, 0, 3, 3, 1, 1, 1, 1, 2, 2],
         [4, 4, 4, 3, 3, 0, 3, 1, 1, 1, 1, 2, 2],
         [3, 4, 4, 4, 3, 3, 0, 2, 2, 2, 2, 1, 1],
         [3, 2, 2, 1, 1, 1, 2, 0, 3, 4, 4, 4, 3],
         [3, 2, 2, 1, 1, 1, 2, 3, 0, 3, 4, 4, 4],
         [3, 2, 2, 1, 1, 1, 2, 4, 3, 0, 3, 3, 4],
         [3, 2, 2, 1, 1, 1, 2, 4, 4, 3, 0, 3, 3],
         [4, 1, 1, 2, 2, 2, 1, 4, 4, 3, 3, 0, 3],
         [4, 1, 1, 2, 2, 2, 1, 3, 4, 4, 3, 3, 0]],
      [[0, 3, 0, 0, 0, 4, 1, 1, 1, 2, 0, 1, 1, 1, 2, 0, 2, 2, 0, 2, 0, 1, 1, 1, 0],
       [0, 3, 0, 0, 0, 1, 1, 1, 1, 1, 0, 1, 1, 1, 1, 0, 2, 2, 0, 2, 0, 1, 1, 1, 0],
       [0, 4, 0, 0, 0, 1, 1, 1, 1, 1, 0, 1, 1, 1, 1, 0, 1, 1, 0, 1, 0, 2, 2, 2, 0],
       [0, 4, 0, 0, 0, 2, 1, 1, 1, 1, 0, 1, 1, 1, 1, 0, 1, 1, 0, 1, 0, 2, 2, 2, 0],
       [0, 4, 0, 0, 0, 2, 1, 1, 1, 1, 0, 1, 1, 1, 1, 0, 1, 1, 0, 1, 0, 2, 2, 2, 0],
       [0, 3, 0, 0, 0, 2, 1, 1, 1, 1, 0, 1, 1, 1, 1, 0, 2, 2, 0, 2, 0, 1, 1, 1, 0],
       [0, 3, 0, 0, 0, 1, 1, 1, 1, 1, 0, 1, 1, 1, 1, 0, 2, 2, 0, 2, 0, 1, 1, 1, 0],
       [0, 2, 0, 0, 0, 3, 1, 1, 2, 1, 0, 1, 1, 2, 1, 0, 1, 1, 0, 1, 0, 1, 1, 2, 0],
       [0, 2, 0, 0, 0, 3, 1, 1, 2, 1, 0, 1, 1, 2, 1, 0, 1, 1, 0, 1, 0, 1, 1, 2, 0],
       [0, 2, 0, 0, 0, 4, 1, 1, 1, 2, 0, 1, 1, 1, 2, 0, 1, 1, 0, 2, 0, 1, 1, 1, 0],
       [0, 2, 0, 0, 0, 4, 1, 1, 1, 2, 0, 1, 1, 1, 2, 0, 1, 1, 0, 2, 0, 1, 1, 1, 0],
       [0, 1, 0, 0, 0, 3, 1, 1, 2, 1, 0, 1, 1, 2, 1, 0, 1, 1, 0, 1, 0, 1, 1, 2, 0],
       [0, 1, 0, 0, 0, 3, 1, 1, 2, 1, 0, 1, 1, 2, 1, 0, 1, 1, 0, 1, 0, 1, 1, 2, 0]]⟩,
    ⟨2, [[0]],
      [[0, 0, 1, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 1, 1, 1, 0, 0, 1, 1, 0, 1]]⟩,
    ⟨2, [[0]],
      [[0, 0, 1, 0, 0, 0, 1, 1, 1, 1, 2, 1, 1, 1, 1, 0, 1, 1, 1, 0, 0, 1, 1, 0, 1]]⟩,
    ⟨2, [[0]],
      [[0, 0, 2, 0, 0, 0, 1, 1, 1, 1, 2, 1, 1, 1, 1, 0, 1, 1, 1, 0, 0, 1, 1, 0, 1]]⟩,
    ⟨2, [[0, 3, 3, 4, 4, 4, 3, 3, 3, 4, 4, 4, 3],
         [3, 0, 3, 3, 4, 4, 4, 2, 2, 1, 1, 1, 2],
         [3, 3, 0, 3, 3, 4, 4, 2, 2, 1, 1, 1, 2],
         [4, 3, 3, 0, 3, 3, 4, 1, 1, 2, 2, 2, 1],
         [4, 4, 3, 3, 0, 3, 3, 1, 1, 2, 2, 2, 1],
         [4, 4, 4, 3, 3, 0, 3, 1, 1, 2, 2, 2, 1],
         [3, 4, 4, 4, 3, 3, 0, 2, 2, 1, 1, 1, 2],
         [3, 2, 2, 1, 1, 1, 2, 0, 3, 3, 4, 4, 4],
         [3, 2, 2, 1, 1, 1, 2, 3, 0, 3, 3, 4, 4],
         [4, 1, 1, 2, 2, 2, 1, 3, 3, 0, 3, 3, 4],
         [4, 1, 1, 2, 2, 2, 1, 4, 3, 3, 0, 3, 3],
         [4, 1, 1, 2, 2, 2, 1, 4, 4, 3, 3, 0, 3],
         [3, 2, 2, 1, 1, 1, 2, 4, 4, 4, 3, 3, 0]],
      [[0, 0, 3, 0, 0, 0, 1, 1, 2, 1, 3, 1, 1, 2, 1, 0, 2, 2, 2, 0, 0, 1, 1, 0, 1],
       [0, 0, 3, 0, 0, 0, 1, 1, 1, 1, 2, 1, 1, 1, 1, 0, 2, 2, 2, 0, 0, 1, 1, 0, 1],
       [0, 0, 4, 0, 0, 0, 1, 1, 1, 1, 2, 1, 1, 1, 1, 0, 1, 1, 1, 0, 0, 2, 2, 0, 2],
       [0, 0, 4, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 1, 1, 1, 0, 0, 2, 2, 0, 2],
       [0, 0, 4, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 1, 1, 1, 0, 0, 2, 2, 0, 2],
       [0, 0, 3, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 2, 2, 2, 0, 0, 1, 1, 0, 1],
       [0, 0, 3, 0, 0, 0, 1, 1, 1, 1, 2, 1, 1, 1, 1, 0, 2, 2, 2, 0, 0, 1, 1, 0, 1],
       [0, 0, 2, 0, 0, 0, 1, 1, 2, 1, 3, 1, 1, 2, 1, 0, 1, 1, 2, 0, 0, 1, 1, 0, 1],
       [0, 0, 2, 0, 0, 0, 1, 1, 1, 2, 4, 1, 1, 1, 2, 0, 1, 1, 1, 0, 0, 1, 1, 0, 2],
       [0, 0, 1, 0, 0, 0, 1, 1, 1, 2, 4, 1, 1, 1, 2, 0, 1, 1, 1, 0, 0, 1, 1, 0, 2],
       [0, 0, 1, 0, 0, 0, 1, 1, 1, 2, 4, 1, 1, 1, 2, 0, 1, 1, 1, 0, 0, 1, 1, 0, 2],
       [0, 0, 1, 0, 0, 0, 1, 1, 2, 1, 3, 1, 1, 2, 1, 0, 1, 1, 2, 0, 0, 1, 1, 0, 1],
       [0, 0, 2, 0, 0, 0, 1, 1, 2, 1, 3, 1, 1, 2, 1, 0, 1, 1, 2, 0, 0, 1, 1, 0, 1]]⟩,
    ⟨2, [[0, 3, 3, 3, 3, 4, 4, 3, 3, 3, 3, 4, 4],
         [3, 0, 3, 4, 4, 4, 3, 2, 2, 2, 2, 1, 1],
         [3, 3, 0, 3, 4, 4, 4, 2, 2, 2, 2, 1, 1],
         [3, 4, 3, 0, 3, 3, 4, 2, 2, 2, 2, 1, 1],
         [3, 4, 4, 3, 0, 3, 3, 2, 2, 2, 2, 1, 1],
         [4, 4, 4, 3, 3, 0, 3, 1, 1, 1, 1, 2, 2],
         [4, 3, 4, 4, 3, 3, 0, 1, 1, 1, 1, 2, 2],
         [3, 2, 2, 2, 2, 1, 1, 0, 3, 4, 4, 4, 3],
         [3, 2, 2, 2, 2, 1, 1, 3, 0, 3, 4, 4, 4],
         [3, 2, 2, 2, 2, 1, 1, 4, 3, 0, 3, 3, 4],
         [3, 2, 2, 2, 2, 1, 1, 4, 4, 3, 0, 3, 3],
         [4, 1, 1, 1, 1, 2, 2, 4, 4, 3, 3, 0, 3],
         [4, 1, 1, 1, 1, 2, 2, 3, 4, 4, 3, 3, 0]],
      [[0, 0, 4, 0, 0, 0, 1, 1, 1, 2, 4, 1, 1, 1, 2, 0, 1, 1, 1, 0, 0, 2, 2, 0, 2],
       [0, 0, 3, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 2, 2, 2, 0, 0, 1, 1, 0, 1],
       [0, 0, 3, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 2, 2, 2, 0, 0, 1, 1, 0, 1],
       [0, 0, 4, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 1, 1, 1, 0, 0, 2, 2, 0, 2],
       [0, 0, 4, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 1, 1, 1, 0, 0, 2, 2, 0, 2],
       [0, 0, 3, 0, 0, 0, 1, 1, 1, 1, 2, 1, 1, 1, 1, 0, 2, 2, 2, 0, 0, 1, 1, 0, 1],
       [0, 0, 3, 0, 0, 0, 1, 1, 1, 1, 2, 1, 1, 1, 1, 0, 2, 2, 2, 0, 0, 1, 1, 0, 1],
       [0, 0, 1, 0, 0, 0, 1, 1, 2, 1, 3, 1, 1, 2, 1, 0, 1, 1, 2, 0, 0, 1, 1, 0, 1],
       [0, 0, 1, 0, 0, 0, 1, 1, 2, 1, 3, 1, 1, 2, 1, 0, 1, 1, 2, 0, 0, 1, 1, 0, 1],
       [0, 0, 1, 0, 0, 0, 1, 1, 1, 2, 4, 1, 1, 1, 2, 0, 1, 1, 1, 0, 0, 1, 1, 0, 2],
       [0, 0, 1, 0, 0, 0, 1, 1, 1, 2, 4, 1, 1, 1, 2, 0, 1, 1, 1, 0, 0, 1, 1, 0, 2],
       [0, 0, 2, 0, 0, 0, 1, 1, 2, 1, 3, 1, 1, 2, 1, 0, 1, 1, 2, 0, 0, 1, 1, 0, 1],
       [0, 0, 2, 0, 0, 0, 1, 1, 2, 1, 3, 1, 1, 2, 1, 0, 1, 1, 2, 0, 0, 1, 1, 0, 1]]⟩,
    ⟨3, [[0]],
      [[0, 0, 0, 1, 0, 0, 1, 1, 0, 1, 0, 1, 1, 1, 0, 1, 0, 1, 1, 1, 0, 1, 0, 1, 1]]⟩,
    ⟨3, [[0]],
      [[0, 0, 0, 1, 0, 0, 1, 1, 0, 1, 0, 1, 1, 1, 0, 2, 0, 1, 1, 1, 0, 1, 0, 1, 1]]⟩,
    ⟨3, [[0, 3, 3, 3, 3, 4, 4], [3, 0, 3, 4, 4, 4, 3], [3, 3, 0, 3, 4, 4, 4],
         [3, 4, 3, 0, 3, 3, 4], [3, 4, 4, 3, 0, 3, 3], [4, 4, 4, 3, 3, 0, 3],
         [4, 3, 4, 4, 3, 3, 0]],
      [[0, 0, 0, 1, 0, 0, 1, 1, 0, 2, 0, 1, 1, 1, 0, 4, 0, 1, 1, 2, 0, 1, 0, 1, 2],
       [0, 0, 0, 2, 0, 0, 1, 1, 0, 1, 0, 1, 1, 2, 0, 3, 0, 1, 2, 1, 0, 1, 0, 2, 1],
       [0, 0, 0, 2, 0, 0, 1, 1, 0, 1, 0, 1, 1, 2, 0, 3, 0, 1, 2, 1, 0, 1, 0, 2, 1],
       [0, 0, 0, 1, 0, 0, 1, 1, 0, 2, 0, 1, 1, 1, 0, 4, 0, 1, 1, 2, 0, 1, 0, 1, 2],
       [0, 0, 0, 1, 0, 0, 1, 1, 0, 2, 0, 1, 1, 1, 0, 4, 0, 1, 1, 2, 0, 1, 0, 1, 2],
       [0, 0, 0, 2, 0, 0, 1, 1, 0, 1, 0, 1, 1, 2, 0, 3, 0, 1, 2, 1, 0, 1, 0, 2, 1],
       [0, 0, 0, 2, 0, 0, 1, 1, 0, 1, 0, 1, 1, 2, 0, 3, 0, 1, 2, 1, 0, 1, 0, 2, 1]]⟩,
    ⟨3, [[0]],
      [[0, 0, 0, 2, 0, 0, 1, 1, 0, 1, 0, 1, 1, 1, 0, 2, 0, 1, 1, 1, 0, 1, 0, 1, 1]]⟩,
    ⟨4, [[0]],
      [[0, 0, 0, 0, 1, 0, 1, 1, 1, 0, 0, 1, 1, 0, 1, 0, 1, 0, 1, 1, 1, 0, 1, 1, 0]]⟩,
    ⟨4, [[0]],
      [[0, 0, 0, 0, 1, 0, 1, 1, 1, 0, 0, 1, 1, 0, 1, 0, 1, 0, 1, 1, 2, 0, 1, 1, 0]]⟩,
    ⟨4, [[0, 3, 3, 4, 4, 4, 3], [3, 0, 3, 3, 4, 4, 4], [3, 3, 0, 3, 3, 4, 4],
         [4, 3, 3, 0, 3, 3, 4], [4, 4, 3, 3, 0, 3, 3], [4, 4, 4, 3, 3, 0, 3],
         [3, 4, 4, 4, 3, 3, 0]],
      [[0, 0, 0, 0, 1, 0, 1, 1, 2, 0, 0, 1, 1, 0, 1, 0, 1, 0, 2, 1, 3, 0, 1, 2, 0],
       [0, 0, 0, 0, 1, 0, 1, 1, 2, 0, 0, 1, 1, 0, 1, 0, 1, 0, 2, 1, 3, 0, 1, 2, 0],
       [0, 0, 0, 0, 2, 0, 1, 1, 1, 0, 0, 1, 1, 0, 2, 0, 1, 0, 1, 2, 4, 0, 1, 1, 0],
       [0, 0, 0, 0, 2, 0, 1, 1, 1, 0, 0, 1, 1, 0, 2, 0, 1, 0, 1, 2, 4, 0, 1, 1, 0],
       [0, 0, 0, 0, 2, 0, 1, 1, 1, 0, 0, 1, 1, 0, 2, 0, 1, 0, 1, 2, 4, 0, 1, 1, 0],
       [0, 0, 0, 0, 1, 0, 1, 1, 2, 0, 0, 1, 1, 0, 1, 0, 1, 0, 2, 1, 3, 0, 1, 2, 0],
       [0, 0, 0, 0, 1, 0, 1, 1, 2, 0, 0, 1, 1, 0, 1, 0, 1, 0, 2, 1, 3, 0, 1, 2, 0]]⟩,
    ⟨4, [[0]],
      [[0, 0, 0, 0, 2, 0, 1, 1, 1, 0, 0, 1, 1, 0, 1, 0, 1, 0, 1, 1, 2, 0, 1, 1, 0]]⟩]
  seeds := FastRef.words
    [0x10000004000001, 0x10000004000]
  plans := [
    [[0, 0, 0, 1, 1], [0, 1, 0]], [[0, 0, 0, 2, 2], [1, 1, 0]], [[0, 0, 0, 3, 3], [2, 1, 0]],
    [[0, 0, 0, 4, 4], [2, 1, 0]], [[1, 0, 1, 1, 1], [3, 1, 0]], [[1, 0, 1, 1, 2], [4, 0, 1]],
    [[1, 0, 1, 1, 3], [6, 0, 1]], [[1, 0, 1, 1, 4], [6, 1, 0]], [[1, 0, 1, 2, 1], [4, 1, 0]],
    [[1, 0, 1, 2, 2], [5, 1, 0]], [[1, 0, 1, 2, 3], [6, 0, 1]], [[1, 0, 1, 2, 4], [6, 0, 1]],
    [[1, 0, 1, 3, 1], [6, 1, 0]], [[1, 0, 1, 3, 2], [6, 1, 0]], [[1, 0, 1, 3, 4], [6, 0, 1]],
    [[1, 0, 1, 4, 1], [6, 0, 1]], [[1, 0, 1, 4, 2], [6, 1, 0]], [[1, 0, 1, 4, 3], [6, 1, 0]],
    [[2, 0, 2, 1, 1], [7, 1, 0]], [[2, 0, 2, 1, 2], [8, 0, 1]], [[2, 0, 2, 1, 3], [11, 0, 1]],
    [[2, 0, 2, 1, 4], [11, 0, 1]], [[2, 0, 2, 2, 1], [8, 1, 0]], [[2, 0, 2, 2, 2], [9, 1, 0]],
    [[2, 0, 2, 2, 3], [11, 0, 1]], [[2, 0, 2, 2, 4], [10, 0, 1]], [[2, 0, 2, 3, 1], [11, 1, 0]],
    [[2, 0, 2, 3, 2], [11, 1, 0]], [[2, 0, 2, 3, 3], [10, 1, 0]], [[2, 0, 2, 4, 1], [11, 1, 0]],
    [[2, 0, 2, 4, 2], [10, 1, 0]], [[2, 0, 2, 4, 4], [11, 1, 0]], [[3, 0, 3, 1, 1], [12, 1, 0]],
    [[3, 0, 3, 1, 2], [13, 0, 1]], [[3, 0, 3, 1, 4], [14, 0, 1]], [[3, 0, 3, 2, 1], [13, 1, 0]],
    [[3, 0, 3, 2, 2], [15, 1, 0]], [[3, 0, 3, 2, 3], [14, 0, 1]], [[3, 0, 3, 3, 2], [14, 1, 0]],
    [[3, 0, 3, 4, 1], [14, 1, 0]], [[4, 0, 4, 1, 1], [16, 1, 0]], [[4, 0, 4, 1, 2], [17, 0, 1]],
    [[4, 0, 4, 1, 3], [18, 0, 1]], [[4, 0, 4, 2, 1], [17, 1, 0]], [[4, 0, 4, 2, 2], [19, 1, 0]],
    [[4, 0, 4, 2, 4], [18, 0, 1]], [[4, 0, 4, 3, 1], [18, 1, 0]], [[4, 0, 4, 4, 2], [18, 1, 0]]]

set_option Elab.async false

/-- The check of the patch 0 of `ra1872Patches`. -/
theorem ra1872_tile0 : ra1872Patches.checkTile 5 0 = true := by
  decide +kernel

/-- The check of the patch 1 of `ra1872Patches`. -/
theorem ra1872_tile1 : ra1872Patches.checkTile 5 1 = true := by
  decide +kernel

/-- The check of the patch 2 of `ra1872Patches`. -/
theorem ra1872_tile2 : ra1872Patches.checkTile 5 2 = true := by
  decide +kernel

/-- The check of the patch 3 of `ra1872Patches`. -/
theorem ra1872_tile3 : ra1872Patches.checkTile 5 3 = true := by
  decide +kernel

/-- The check of the patch 4 of `ra1872Patches`. -/
theorem ra1872_tile4 : ra1872Patches.checkTile 5 4 = true := by
  decide +kernel

/-- The check of the patch 5 of `ra1872Patches`. -/
theorem ra1872_tile5 : ra1872Patches.checkTile 5 5 = true := by
  decide +kernel

/-- The check of the patch 6 of `ra1872Patches`. -/
theorem ra1872_tile6 : ra1872Patches.checkTile 5 6 = true := by
  decide +kernel

/-- The check of the patch 7 of `ra1872Patches`. -/
theorem ra1872_tile7 : ra1872Patches.checkTile 5 7 = true := by
  decide +kernel

/-- The check of the patch 8 of `ra1872Patches`. -/
theorem ra1872_tile8 : ra1872Patches.checkTile 5 8 = true := by
  decide +kernel

/-- The check of the patch 9 of `ra1872Patches`. -/
theorem ra1872_tile9 : ra1872Patches.checkTile 5 9 = true := by
  decide +kernel

/-- The check of the patch 10 of `ra1872Patches`. -/
theorem ra1872_tile10 : ra1872Patches.checkTile 5 10 = true := by
  decide +kernel

/-- The check of the patch 11 of `ra1872Patches`. -/
theorem ra1872_tile11 : ra1872Patches.checkTile 5 11 = true := by
  decide +kernel

/-- The check of the patch 12 of `ra1872Patches`. -/
theorem ra1872_tile12 : ra1872Patches.checkTile 5 12 = true := by
  decide +kernel

/-- The check of the patch 13 of `ra1872Patches`. -/
theorem ra1872_tile13 : ra1872Patches.checkTile 5 13 = true := by
  decide +kernel

/-- The check of the patch 14 of `ra1872Patches`. -/
theorem ra1872_tile14 : ra1872Patches.checkTile 5 14 = true := by
  decide +kernel

/-- The check of the patch 15 of `ra1872Patches`. -/
theorem ra1872_tile15 : ra1872Patches.checkTile 5 15 = true := by
  decide +kernel

/-- The check of the patch 16 of `ra1872Patches`. -/
theorem ra1872_tile16 : ra1872Patches.checkTile 5 16 = true := by
  decide +kernel

/-- The check of the patch 17 of `ra1872Patches`. -/
theorem ra1872_tile17 : ra1872Patches.checkTile 5 17 = true := by
  decide +kernel

/-- The check of the patch 18 of `ra1872Patches`. -/
theorem ra1872_tile18 : ra1872Patches.checkTile 5 18 = true := by
  decide +kernel

/-- The check of the patch 19 of `ra1872Patches`. -/
theorem ra1872_tile19 : ra1872Patches.checkTile 5 19 = true := by
  decide +kernel

/-- The check of the plans 0 to 15 of `ra1872Patches`. -/
theorem ra1872_plans0 : ra1872Patches.checkPlans 5 0 16 = true := by
  decide +kernel

/-- The check of the plans 16 to 31 of `ra1872Patches`. -/
theorem ra1872_plans1 : ra1872Patches.checkPlans 5 16 16 = true := by
  decide +kernel

/-- The check of the plans 32 to 47 of `ra1872Patches`. -/
theorem ra1872_plans2 : ra1872Patches.checkPlans 5 32 16 = true := by
  decide +kernel

/-- The algebra $1872_{3013}$ is representable: the certificate of patches `ra1872Patches` passes
its checks, which gives a representation on the natural numbers. -/
theorem representable_ra1872 : Representable (ComplexAlgebra ra1872) :=
  IntegralAtom.representable_of_patches ra1872Patches (by decide +kernel)
    (FastRef.allLt_succ ra1872_tile19 <|
      FastRef.allLt_succ ra1872_tile18 <|
      FastRef.allLt_succ ra1872_tile17 <|
      FastRef.allLt_succ ra1872_tile16 <|
      FastRef.allLt_succ ra1872_tile15 <|
      FastRef.allLt_succ ra1872_tile14 <|
      FastRef.allLt_succ ra1872_tile13 <|
      FastRef.allLt_succ ra1872_tile12 <|
      FastRef.allLt_succ ra1872_tile11 <|
      FastRef.allLt_succ ra1872_tile10 <|
      FastRef.allLt_succ ra1872_tile9 <|
      FastRef.allLt_succ ra1872_tile8 <|
      FastRef.allLt_succ ra1872_tile7 <|
      FastRef.allLt_succ ra1872_tile6 <|
      FastRef.allLt_succ ra1872_tile5 <|
      FastRef.allLt_succ ra1872_tile4 <|
      FastRef.allLt_succ ra1872_tile3 <|
      FastRef.allLt_succ ra1872_tile2 <|
      FastRef.allLt_succ ra1872_tile1 <|
      FastRef.allLt_succ ra1872_tile0 <|
      FastRef.allLt_zero)
    48 (by decide +kernel)
    (Patches.Data.checkPlan_batch ra1872_plans2 <|
      Patches.Data.checkPlan_batch ra1872_plans1 <|
      Patches.Data.checkPlan_batch ra1872_plans0 <|
      Patches.Data.checkPlan_zero)
    (by decide +kernel)

end RACatalog.S4N0
