/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Catalog.Atoms5.S4N0.RA1658
public import Solution.Theory.Distinct
public import Solution.Theory.FastTable

/-!
# The integral relation algebra $1658_{3013}$ is representable
-/

@[expose] public section

namespace RACatalog.S4N0

open Cslib.RelationAlgebra IntegralAtom

/-- The mask of the cycles of `ra1658`, which is the least labelling of its isomorphism
class. -/
theorem mask_ra1658 :
    IsoClass.HasLeastMask (s := 4) (n := 0)
      [31, 62, 93, 124, 37, 56, 43, 81, 49, 106, 68, 87, 74, 112, 99, 118, 38, 39, 44, 69]
      ⟦⟨_, (inferInstance : LawfulAtomStructure ra1658)⟩⟧ 0x1f95bd0935d6459dbf13d6f7c5041041 :=
  ⟨⟨_, _, rfl, by decide +kernel⟩, by decide +kernel⟩

/-- The table of $1658_{3013}$, a representation on 45 points: entry `c - 1` lists the rows of the
atom `c`, where row `x` is the number (`FastRef.words`) whose bit `y` is set when `c` is the atom
from `x` to `y`. -/
noncomputable def ra1658Table : List (List (List ℕ)) :=
  [[[0xe47248e4600], [0x904a4d27b0], [0xd26912091b0], [0x11c91b923800], [0x41498253586],
    [0x9a243488386], [0x1238e471c800], [0x9320905a436], [0x484d2681236], [0xac5624c0123],
    [0x4120c8f6093], [0x12a951236048], [0x15449ab0011c], [0x9919070c9a], [0x162244ab0c41],
    [0x93aa55000e4], [0x123048246cd2], [0x48b15886c09], [0xa5528012693], [0x48246c24723],
    [0x1158aec09048], [0x1624d0015954], [0x98e6188362], [0x15420e1a5409], [0x9ab1002a8ac],
    [0x11c048d8132a], [0x41aa0dac441], [0x11500295349a], [0x48d8122391c], [0xa5d84548241],
    [0x12a002694b62], [0x41c34709154], [0xacc31062a09], [0xd20058ac4a5], [0xe41b0241315],
    [0x91b552a848], [0x8ac55a4d2], [0x1b024121c8e4], [0x1b052a941209], [0x9534a2b2a],
    [0x18620b9090ac], [0x186560254a41], [0x694aa5515], [0x367210482a5], [0x3604ab15848]],
   [[0x1008001009b0], [0xc0600100848], [0x1008000c0648], [0x20024004186], [0x18023004041],
    [0x2001c003041], [0x4100820036], [0x40c0620009], [0x3100818009], [0x10080136004],
    [0x28140109004], [0x100800c9003], [0x80020430c20], [0x140020a08220], [0x80018408218],
    [0x4402006d00], [0x4a05001300], [0x34020012c0], [0x2016c00804], [0x5029200804],
    [0x2011200603], [0x80106182080], [0x140101045080], [0x800c1042140], [0x20400d90010],
    [0x20a00268010], [0x18400250028], [0x2d80084020], [0x5240144020], [0x2240083018],
    [0x10c30800480], [0x28208800a80], [0x10208600540], [0x1001b2010002], [0x10004d028002],
    [0xc004a010005], [0x1b00100a0100], [0x48028160100], [0x480100980c0], [0x186084000410],
    [0x41144000a10], [0x41083000428], [0x36800402002], [0x9800a05002], [0x9600402005]],
   [[0x4e], [0x100800000005], [0x100803], [0x71], [0x20004000028], [0x20004018], [0x189],
    [0x100800140], [0x40000200c0], [0x9c00], [0x10080000a00], [0x100604], [0xe200],
    [0x80000405000], [0x20003020], [0x31200], [0x402028000], [0x4000018100], [0x1380000],
    [0x2010140000], [0xc0804], [0x1c40000], [0x80000a02000], [0x100600080], [0x6240000],
    [0x405010000], [0x20003000010], [0x270000000], [0x2028080000], [0x18004020], [0x388000000],
    [0x10140000400], [0xc0800080], [0xc48000000], [0xa02010000], [0x100600000002],
    [0x4e000000000], [0x5010080000], [0x3000020100], [0x71000000000], [0x28080000400],
    [0x18004000010], [0x189000000000], [0x140000402000], [0xc0800000002]],
   [[0x1b0db61b000], [0x361b5a2d000], [0x2d16ec36000], [0xc36c06d8600], [0x186b40da8a00],
    [0x145d80b70c00], [0xd861b0c3600], [0x168c36185a00], [0x1b0a2d146c00], [0x143a1da000d8],
    [0x186c33600168], [0xc562ec001b0], [0x2bb450c00c3], [0x366c6180145], [0x1dd83140186],
    [0x168158ac001b], [0xd81b0d8002d], [0x1b00e8740036], [0x158ac002d168], [0x1b0d8001b0d8],
    [0xe87400361b0], [0x1da2802862b], [0x36618030c1d], [0x2bc30018a36], [0x1450e8005743],
    [0xc31b0006cc5], [0x186158003b86], [0xe8005628b45], [0x1b0006c186c3], [0x158003a30d86],
    [0xc500516b01d], [0x1860030f602b], [0x14300619d036], [0x2d000743b58], [0x1b000d86ce8],
    [0x36000ac57b0], [0x743a05a2d], [0xd86c0361b], [0xac5606c36], [0x628b5d0c5], [0xc306f6143],
    [0xa18dab186], [0x16b158ae8], [0xde1b0d58], [0x1b50e87b0]]]

/-- The algebra $1658_{3013}$ is representable: the table `ra1658Table` is a representation on 45
points, which comes from the distances in the line graph of Tutte's 8-cage. -/
theorem representable_ra1658 : Representable (ComplexAlgebra ra1658) :=
  IntegralAtom.representable_of_fastTable 0x1f95bd0935d6459dbf13d6f7c5041041 45
    ra1658Table (by decide +kernel) (by decide +kernel)
    (FastTable.covered_of_checkRows (by decide +kernel))

end RACatalog.S4N0
