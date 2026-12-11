/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Theory.FarCensus

/-!
# The graphs of the census of far graphs for $2997_{3013}$

The graphs on `k` vertices with `GraphLaws` (`Solution.Theory.FarGraphs`), up to isomorphism, for
`k` from 1 to 10: `graphs<k>` lists them.
-/

@[expose] public section

namespace RACatalog.S4N0.RA2997

open Cslib.RelationAlgebra Bounded

/-- The graphs on 1 vertices. -/
def graphs1 : Bank ℕ :=
  (.leaf 0x0)

/-- The graphs on 2 vertices. -/
def graphs2 : Bank ℕ :=
  (.fork (.leaf 0x0) (.leaf 0x400))

/-- The graphs on 3 vertices. -/
def graphs3 : Bank ℕ :=
  (.fork (.fork (.leaf 0x0) (.leaf 0x300000)) (.leaf 0x100000))

/-- The graphs on 4 vertices. -/
def graphs4 : Bank ℕ :=
  (.fork (.fork (.fork (.leaf 0x0) (.leaf 0x80100000)) (.fork (.leaf 0xc0000000)
      (.leaf 0xc0300000))) (.fork (.fork (.leaf 0x40000000) (.leaf 0xc0100000))
      (.leaf 0x1c0000000)))

/-- The graphs on 5 vertices. -/
def graphs5 : Bank ℕ :=
  (.fork (.fork (.fork (.fork (.leaf 0x60040000000) (.leaf 0x30000000000)) (.fork
      (.leaf 0x30080100000) (.leaf 0x300c0000000))) (.fork (.fork (.leaf 0x700c0000000)
      (.leaf 0x20040000000)) (.leaf 0x0))) (.fork (.fork (.fork (.leaf 0x70040000000)
      (.leaf 0x70000000000)) (.leaf 0x600c0100000)) (.fork (.fork (.leaf 0x701c0000000)
      (.leaf 0x30040000000)) (.leaf 0x10000000000))))

/-- The graphs on 6 vertices. -/
def graphs6 : Bank ℕ :=
  (.fork (.fork (.fork (.fork (.fork (.leaf 0x38010000000000) (.leaf 0x1c0500c0000000)) (.fork
      (.leaf 0x1c030040000000) (.leaf 0x600c0100000))) (.fork (.fork (.leaf 0x2c070000000000)
      (.leaf 0x70040000000)) (.fork (.leaf 0x1c060040000000) (.leaf 0x1c000000000000)))) (.fork
      (.fork (.fork (.leaf 0x34030000000000) (.leaf 0x1c0701c0000000)) (.fork
      (.leaf 0xc060040000000) (.leaf 0x4000000000000))) (.fork (.fork (.leaf 0x14020040000000)
      (.leaf 0x701c0000000)) (.fork (.leaf 0x1c0300c0000000) (.leaf 0xc010000000000))))) (.fork
      (.fork (.fork (.fork (.leaf 0x30030000000000) (.leaf 0x1c0700c0000000)) (.fork
      (.leaf 0x38030040000000) (.leaf 0x0))) (.fork (.fork (.leaf 0x10020040000000)
      (.leaf 0x700c0000000)) (.fork (.leaf 0x38070040000000) (.leaf 0x8010000000000)))) (.fork
      (.fork (.fork (.leaf 0x70030000000000) (.leaf 0x60040000000)) (.fork (.leaf 0x18060040000000)
      (.leaf 0xc000000000000))) (.fork (.fork (.leaf 0x1c020040000000) (.leaf 0x30080100000))
      (.fork (.leaf 0x180500c0000000) (.leaf 0xc030000000000))))))

/-- A part of `graphs7`. -/
def graphs7_0 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x1c00c000000000000)
      (.leaf 0x1000000000000000)) (.leaf 0x7038030040000000)) (.fork (.leaf 0x3030030000000000)
      (.leaf 0xc060040000000))) (.fork (.fork (.leaf 0x29018010000000000) (.leaf 0x34030000000000))
      (.fork (.leaf 0x7014020040000000) (.leaf 0x1c0701c0000000)))) (.fork (.fork (.fork (.fork
      (.leaf 0xe00c010000000000) (.leaf 0x3004000000000000)) (.leaf 0x7038070040000000)) (.fork
      (.leaf 0x1c034030000000000) (.leaf 0x1c0300c0000000))) (.fork (.fork
      (.leaf 0xe014030000000000) (.leaf 0x14020040000000)) (.fork (.leaf 0x7018030040000000)
      (.leaf 0x701c0000000))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0xc008010000000000)
      (.leaf 0x7000000000000000)) (.leaf 0x701c060040000000)) (.fork (.leaf 0x1c030030000000000)
      (.leaf 0x1c060040000000))) (.fork (.fork (.leaf 0x7038010000000000) (.leaf 0x2c070000000000))
      (.fork (.leaf 0xe014020040000000) (.leaf 0x70040000000)))) (.fork (.fork (.fork
      (.leaf 0xb018010000000000) (.leaf 0x38010000000000)) (.fork (.leaf 0x7010020040000000)
      (.leaf 0x1c0500c0000000))) (.fork (.fork (.leaf 0x38014030000000000)
      (.leaf 0x1c030040000000)) (.fork (.leaf 0xe018030040000000) (.leaf 0x600c0100000)))))) (.fork
      (.fork (.fork (.fork (.fork (.fork (.leaf 0x1901c000000000000) (.leaf 0x3000000000000000))
      (.leaf 0x7018060040000000)) (.fork (.leaf 0x7030030000000000) (.leaf 0x18060040000000)))
      (.fork (.fork (.leaf 0x1a01c010000000000) (.leaf 0x70030000000000)) (.fork
      (.leaf 0xc014020040000000) (.leaf 0x60040000000)))) (.fork (.fork (.fork (.fork
      (.leaf 0x9018010000000000) (.leaf 0x300c000000000000)) (.leaf 0x70180500c0000000)) (.fork
      (.leaf 0x3010020040000000) (.leaf 0x180500c0000000))) (.fork (.fork
      (.leaf 0x1c014030000000000) (.leaf 0x1c020040000000)) (.fork (.leaf 0xc018030040000000)
      (.leaf 0x30080100000))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0xd008010000000000)
      (.leaf 0x2004000000000000)) (.leaf 0xe01c060040000000)) (.fork (.leaf 0xe034030000000000)
      (.leaf 0x38070040000000))) (.fork (.fork (.leaf 0xe038010000000000) (.leaf 0x10020040000000))
      (.fork (.leaf 0x1c01c020040000000) (.leaf 0x700c0000000)))) (.fork (.fork (.fork
      (.leaf 0xe018010000000000) (.leaf 0x30030000000000)) (.fork (.leaf 0x6014020040000000)
      (.leaf 0x1c0700c0000000))) (.fork (.fork (.leaf 0xb01c030000000000) (.leaf 0x38030040000000))
      (.fork (.leaf 0x7028030040000000) (.leaf 0x0))))))

/-- The graphs on 7 vertices. -/
def graphs7 : Bank ℕ :=
  graphs7_0

/-- A part of `graphs8`. -/
def graphs8_0 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0xe007000000000000000)
      (.leaf 0xe038010000000000)) (.leaf 0x380a018010000000000)) (.fork (.fork
      (.leaf 0xe007008010000000000) (.leaf 0x10020040000000)) (.leaf 0x3407030030000000000)))
      (.fork (.fork (.fork (.leaf 0x1c00c00c000000000000) (.leaf 0x1c01c020040000000))
      (.leaf 0x2c06014030000000000)) (.fork (.fork (.leaf 0x340c00c010000000000)
      (.leaf 0x700c0000000)) (.leaf 0x1c1c01c020040000000)))) (.fork (.fork (.fork (.fork
      (.leaf 0x4c0e004000000000000) (.leaf 0xe034030000000000)) (.leaf 0x380e018010000000000))
      (.fork (.fork (.leaf 0x580d008010000000000) (.leaf 0x38070040000000))
      (.leaf 0x1c07010020040000000))) (.fork (.fork (.fork (.leaf 0x2404008010000000000)
      (.leaf 0xe01c060040000000)) (.leaf 0x1c00a014030000000000)) (.fork (.fork
      (.leaf 0xd00e00c010000000000) (.leaf 0x801000000000000000)) (.leaf 0xd008010000000000)))))
      (.fork (.fork (.fork (.fork (.fork (.leaf 0x6406004000000000000) (.leaf 0xb01c030000000000))
      (.leaf 0x700b018010000000000)) (.fork (.fork (.leaf 0x300c008010000000000)
      (.leaf 0x38030040000000)) (.leaf 0x1c0e034030000000000))) (.fork (.fork (.fork
      (.leaf 0x341c00c000000000000) (.leaf 0x7028030040000000)) (.leaf 0x340a014030000000000))
      (.fork (.fork (.leaf 0x10c0c00c010000000000) (.leaf 0x0)) (.leaf 0x700e01c030040000000))))
      (.fork (.fork (.fork (.fork (.leaf 0xe00700c000000000000) (.leaf 0x6014020040000000))
      (.leaf 0x1c0c00c030000000000)) (.fork (.fork (.leaf 0x700600c010000000000)
      (.leaf 0x1c0700c0000000)) (.leaf 0x1c0e014020040000000))) (.fork (.fork (.fork
      (.leaf 0x3405008010000000000) (.leaf 0x30030000000000)) (.leaf 0x1c1c014030000000000)) (.fork
      (.leaf 0x140a018010000000000) (.leaf 0xe018010000000000)))))) (.fork (.fork (.fork (.fork
      (.fork (.fork (.leaf 0x7003004000000000000) (.leaf 0x1c014030000000000))
      (.leaf 0x1840a018010000000000)) (.fork (.fork (.leaf 0x140c008010000000000)
      (.leaf 0x1c020040000000)) (.leaf 0x8c07030030000000000))) (.fork (.fork (.fork
      (.leaf 0xd00d00c000000000000) (.leaf 0xc018030040000000)) (.leaf 0x1c0a014030000000000))
      (.fork (.fork (.leaf 0x480c00c010000000000) (.leaf 0x30080100000))
      (.leaf 0x1c0c018030040000000)))) (.fork (.fork (.fork (.fork (.leaf 0x700300c000000000000)
      (.leaf 0x3010020040000000)) (.leaf 0x1c07038010000000000)) (.fork (.fork
      (.leaf 0x2c0600c010000000000) (.leaf 0x180500c0000000)) (.leaf 0xe007010020040000000)))
      (.fork (.fork (.fork (.leaf 0x2805008010000000000) (.leaf 0x70180500c0000000))
      (.leaf 0x2c0e014030000000000)) (.fork (.fork (.leaf 0xa407018010000000000)
      (.leaf 0xc03000000000000000)) (.leaf 0x9018010000000000))))) (.fork (.fork (.fork (.fork
      (.fork (.leaf 0x16006004000000000000) (.leaf 0x7030030000000000))
      (.leaf 0xe00b018010000000000)) (.fork (.fork (.leaf 0x10c0c008010000000000)
      (.leaf 0x18060040000000)) (.leaf 0x1c07070030000000000))) (.fork (.fork (.fork
      (.leaf 0x381901c000000000000) (.leaf 0x7018060040000000)) (.leaf 0xa80a014030000000000))
      (.fork (.fork (.leaf 0x1c0e00c010000000000) (.leaf 0xc00000000000000000))
      (.leaf 0x1901c000000000000)))) (.fork (.fork (.fork (.fork (.leaf 0x540c00c000000000000)
      (.leaf 0xc014020040000000)) (.leaf 0x340c00c030000000000)) (.fork (.fork
      (.leaf 0x1c0c00c010000000000) (.leaf 0x60040000000)) (.leaf 0x540e014020040000000))) (.fork
      (.fork (.fork (.leaf 0x7005008010000000000) (.leaf 0x70030000000000))
      (.leaf 0x1c07030030000000000)) (.fork (.leaf 0x300a018010000000000)
      (.leaf 0x1a01c010000000000))))))

/-- A part of `graphs8`. -/
def graphs8_1 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x7002004000000000000)
      (.leaf 0xe014030000000000)) (.leaf 0xa40a018010000000000)) (.fork (.fork
      (.leaf 0xc0c008010000000000) (.leaf 0x14020040000000)) (.leaf 0x7007030030000000000))) (.fork
      (.fork (.fork (.leaf 0x580d00c000000000000) (.leaf 0x7018030040000000))
      (.leaf 0x7006014030000000000)) (.fork (.fork (.leaf 0x380c00c010000000000)
      (.leaf 0x701c0000000)) (.leaf 0x381c01c020040000000)))) (.fork (.fork (.fork (.fork
      (.leaf 0x580e004000000000000) (.leaf 0x1c034030000000000)) (.leaf 0xa40e018010000000000))
      (.fork (.fork (.leaf 0x700d008010000000000) (.leaf 0x1c0300c0000000))
      (.leaf 0x3807010020040000000))) (.fork (.fork (.fork (.leaf 0x2c04008010000000000)
      (.leaf 0x7038070040000000)) (.leaf 0x1c0e014030000000000)) (.fork (.fork
      (.leaf 0x3806018010000000000) (.leaf 0xc01000000000000000)) (.leaf 0xe00c010000000000)))))
      (.fork (.fork (.fork (.fork (.fork (.leaf 0x6806004000000000000) (.leaf 0x3030030000000000))
      (.leaf 0xa40b018010000000000)) (.fork (.fork (.leaf 0x340c008010000000000)
      (.leaf 0xc060040000000)) (.leaf 0x340e034030000000000))) (.fork (.fork (.fork
      (.leaf 0x701c00c000000000000) (.leaf 0x7038030040000000)) (.leaf 0x700a014030000000000))
      (.fork (.fork (.leaf 0x1480c00c010000000000) (.leaf 0x400000000000000000))
      (.leaf 0x1c00c000000000000)))) (.fork (.fork (.fork (.fork (.leaf 0x4c0c00c000000000000)
      (.leaf 0x7014020040000000)) (.leaf 0x300c00c030000000000)) (.fork (.fork
      (.leaf 0x1240600c010000000000) (.leaf 0x1c0701c0000000)) (.leaf 0x380e014020040000000)))
      (.fork (.fork (.fork (.leaf 0x3805008010000000000) (.leaf 0x34030000000000))
      (.leaf 0xa81c014030000000000)) (.fork (.leaf 0x1c0a018010000000000)
      (.leaf 0x29018010000000000)))))) (.fork (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x6006004000000000000) (.leaf 0x38014030000000000)) (.leaf 0x1c0b018010000000000))
      (.fork (.fork (.leaf 0x1c0c008010000000000) (.leaf 0x1c030040000000))
      (.leaf 0x8c1c030030000000000))) (.fork (.fork (.fork (.leaf 0x1c1c00c000000000000)
      (.leaf 0xe018030040000000)) (.leaf 0x300a014030000000000)) (.fork (.fork
      (.leaf 0x580c00c010000000000) (.leaf 0x600c0100000)) (.leaf 0x700e018030040000000)))) (.fork
      (.fork (.fork (.fork (.leaf 0x680500c000000000000) (.leaf 0x7010020040000000))
      (.leaf 0x380e038010000000000)) (.fork (.fork (.leaf 0x340600c010000000000)
      (.leaf 0x1c0500c0000000)) (.leaf 0x1c0c014020040000000))) (.fork (.fork (.fork
      (.leaf 0x2c05008010000000000) (.leaf 0x38010000000000)) (.leaf 0xe00e014030000000000)) (.fork
      (.leaf 0xe007018010000000000) (.leaf 0xb018010000000000))))) (.fork (.fork (.fork (.fork
      (.fork (.leaf 0xe007004000000000000) (.leaf 0x1c030030000000000))
      (.leaf 0x1c0e018010000000000)) (.fork (.fork (.leaf 0x380d008010000000000)
      (.leaf 0x1c060040000000)) (.leaf 0x380d02c070000000000))) (.fork (.fork (.fork
      (.leaf 0x2004008010000000000) (.leaf 0x701c060040000000)) (.leaf 0xe00a014030000000000))
      (.fork (.fork (.leaf 0x700e00c010000000000) (.leaf 0x1c00000000000000000))
      (.leaf 0xc008010000000000)))) (.fork (.fork (.fork (.fork (.leaf 0xd00c00c000000000000)
      (.leaf 0xe014020040000000)) (.leaf 0x10c0c00c030000000000)) (.fork (.fork
      (.leaf 0x300c00c010000000000) (.leaf 0x70040000000)) (.leaf 0x700e014020040000000))) (.fork
      (.fork (.fork (.leaf 0x2c07008010000000000) (.leaf 0x2c070000000000))
      (.leaf 0x2c07030030000000000)) (.fork (.leaf 0x340a018010000000000)
      (.leaf 0x7038010000000000))))))

/-- A part of `graphs8`. -/
def graphs8_2 : Bank ℕ :=
  .fork graphs8_0 graphs8_1

/-- The graphs on 8 vertices. -/
def graphs8 : Bank ℕ :=
  graphs8_2

/-- A part of `graphs9`. -/
def graphs9_0 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x3801801000000000000000)
      (.leaf 0x380340a018010000000000)) (.fork (.leaf 0x70381901c000000000000)
      (.leaf 0x7007030030000000000))) (.fork (.fork (.leaf 0xe06406004000000000000)
      (.leaf 0xc0c008010000000000)) (.fork (.leaf 0xd0700d008010000000000)
      (.leaf 0x14020040000000)))) (.fork (.fork (.fork (.leaf 0x1603003004000000000000)
      (.leaf 0x7002004000000000000)) (.fork (.leaf 0x1603805008010000000000)
      (.leaf 0xe014030000000000))) (.fork (.fork (.leaf 0x680600500c000000000000)
      (.leaf 0xa40a018010000000000)) (.leaf 0x520380c00c010000000000)))) (.fork (.fork (.fork
      (.fork (.leaf 0x1901002004000000000000) (.leaf 0x70300c00c030000000000)) (.fork
      (.leaf 0xd02805008010000000000) (.leaf 0x381c01c020040000000))) (.fork (.fork
      (.leaf 0x910300300c000000000000) (.leaf 0x380c00c010000000000)) (.fork
      (.leaf 0xb0700600c010000000000) (.leaf 0x701c0000000)))) (.fork (.fork (.fork
      (.leaf 0x5802806004000000000000) (.leaf 0x580d00c000000000000)) (.fork
      (.leaf 0xb01c0c008010000000000) (.leaf 0x7018030040000000))) (.fork (.fork
      (.leaf 0x3404c0c00c000000000000) (.leaf 0x7006014030000000000))
      (.leaf 0x830301200c010000000000))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x7003403000000000000000) (.leaf 0x290680b018010000000000)) (.fork
      (.leaf 0x1802404008010000000000) (.leaf 0x3807010020040000000))) (.fork (.fork
      (.leaf 0x1c06806004000000000000) (.leaf 0x700d008010000000000)) (.fork
      (.leaf 0x1c0300600c010000000000) (.leaf 0x1c0300c0000000)))) (.fork (.fork (.fork
      (.leaf 0x1c07003004000000000000) (.leaf 0x580e004000000000000)) (.fork
      (.leaf 0xd05005008010000000000) (.leaf 0x1c034030000000000))) (.fork (.fork
      (.leaf 0x2c0680500c000000000000) (.leaf 0xa40e018010000000000))
      (.leaf 0x520580c00c010000000000)))) (.fork (.fork (.fork (.fork
      (.leaf 0x1603402004000000000000) (.leaf 0x2a0700a014030000000000)) (.fork
      (.leaf 0xe03005008010000000000) (.leaf 0xe00c010000000000))) (.fork (.fork
      (.leaf 0xd00280500c000000000000) (.leaf 0x3806018010000000000)) (.fork
      (.leaf 0x700340c00c010000000000) (.leaf 0x300400000000000000000)))) (.fork (.fork (.fork
      (.leaf 0x306006004000000000000) (.leaf 0x2c04008010000000000)) (.fork
      (.leaf 0xd0340c008010000000000) (.leaf 0x7038070040000000))) (.fork (.fork
      (.leaf 0x430d00c00c000000000000) (.leaf 0x1c0e014030000000000))
      (.leaf 0xe0300a018010000000000)))))) (.fork (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x3003003000000000000000) (.leaf 0x450a40a018010000000000)) (.fork
      (.leaf 0x702404008010000000000) (.leaf 0x340e034030000000000))) (.fork (.fork
      (.leaf 0x4906406004000000000000) (.leaf 0x340c008010000000000)) (.fork
      (.leaf 0xe0300600c010000000000) (.leaf 0xc060040000000)))) (.fork (.fork (.fork
      (.leaf 0x9203003004000000000000) (.leaf 0x6806004000000000000)) (.fork
      (.leaf 0x4a03805008010000000000) (.leaf 0x3030030000000000))) (.fork (.fork
      (.leaf 0xe00600500c000000000000) (.leaf 0xa40b018010000000000))
      (.leaf 0xd0580c00c010000000000)))) (.fork (.fork (.fork (.fork
      (.leaf 0x1303002004000000000000) (.leaf 0x1c0300a014030000000000)) (.fork
      (.leaf 0x703005008010000000000) (.leaf 0x1c00c000000000000))) (.fork (.fork
      (.leaf 0x1c0280500c000000000000) (.leaf 0x1480c00c010000000000)) (.fork
      (.leaf 0x2c01c0c00c010000000000) (.leaf 0x100000000000000000000)))) (.fork (.fork (.fork
      (.leaf 0x5802c06004000000000000) (.leaf 0x701c00c000000000000)) (.fork
      (.leaf 0x7001c0c008010000000000) (.leaf 0x7038030040000000))) (.fork (.fork
      (.leaf 0x1a0540c00c000000000000) (.leaf 0x700a014030000000000))
      (.leaf 0x1a02406018010000000000))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x2a06407000000000000000) (.leaf 0x290700b018010000000000)) (.fork
      (.leaf 0x3402c04008010000000000) (.leaf 0x380e014020040000000))) (.fork (.fork
      (.leaf 0x3404c0e004000000000000) (.leaf 0x1240600c010000000000)) (.fork
      (.leaf 0x160340600c010000000000) (.leaf 0x1c0701c0000000)))) (.fork (.fork (.fork
      (.leaf 0x5801c06004000000000000) (.leaf 0x4c0c00c000000000000)) (.fork
      (.leaf 0xd07005008010000000000) (.leaf 0x7014020040000000))) (.fork (.fork
      (.leaf 0x704c0c00c000000000000) (.leaf 0x300c00c030000000000))
      (.leaf 0xd0700e00c010000000000)))) (.fork (.fork (.fork (.fork
      (.leaf 0xd07002004000000000000) (.leaf 0xe0e007010020040000000)) (.fork
      (.leaf 0x1c03005008010000000000) (.leaf 0x29018010000000000))) (.fork (.fork
      (.leaf 0xe0600500c000000000000) (.leaf 0x1c0a018010000000000))
      (.leaf 0x1c0380c00c010000000000))) (.fork (.fork (.fork (.leaf 0xe06006004000000000000)
      (.leaf 0x3805008010000000000)) (.fork (.leaf 0x520340c008010000000000)
      (.leaf 0x34030000000000))) (.fork (.fork (.leaf 0xb01c1c00c000000000000)
      (.leaf 0xa81c014030000000000)) (.leaf 0xe0340a018010000000000))))))

/-- A part of `graphs9`. -/
def graphs9_1 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x3203801000000000000000)
      (.leaf 0x700340a018010000000000)) (.fork (.leaf 0x702004008010000000000)
      (.leaf 0x8c1c030030000000000))) (.fork (.fork (.leaf 0x2a06406004000000000000)
      (.leaf 0x1c0c008010000000000)) (.fork (.leaf 0xb0300600c010000000000)
      (.leaf 0x1c030040000000)))) (.fork (.fork (.fork (.leaf 0x3203003004000000000000)
      (.leaf 0x6006004000000000000)) (.fork (.leaf 0x2903805008010000000000)
      (.leaf 0x38014030000000000))) (.fork (.fork (.leaf 0x860600500c000000000000)
      (.leaf 0x1c0b018010000000000)) (.leaf 0x70580c00c010000000000)))) (.fork (.fork (.fork (.fork
      (.leaf 0x1c01402004000000000000) (.leaf 0x1c0340c00c030000000000)) (.fork
      (.leaf 0x1602805008010000000000) (.leaf 0x700e018030040000000))) (.fork (.fork
      (.leaf 0x1c0700300c000000000000) (.leaf 0x580c00c010000000000)) (.fork
      (.leaf 0x160700600c010000000000) (.leaf 0x600c0100000)))) (.fork (.fork (.fork
      (.leaf 0x3402c06004000000000000) (.leaf 0x1c1c00c000000000000)) (.fork
      (.leaf 0x4301c0c008010000000000) (.leaf 0xe018030040000000))) (.fork (.fork
      (.leaf 0x7004c0c00c000000000000) (.leaf 0x300a014030000000000))
      (.leaf 0xb02406018010000000000))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x2507003000000000000000) (.leaf 0xd0700b018010000000000)) (.fork
      (.leaf 0x702c04008010000000000) (.leaf 0x1c0c014020040000000))) (.fork (.fork
      (.leaf 0x5806806004000000000000) (.leaf 0x340600c010000000000)) (.fork
      (.leaf 0x490300600c010000000000) (.leaf 0x1c0500c0000000)))) (.fork (.fork (.fork
      (.leaf 0x1c08803004000000000000) (.leaf 0x680500c000000000000)) (.fork
      (.leaf 0x707005008010000000000) (.leaf 0x7010020040000000))) (.fork (.fork
      (.leaf 0x3801c0c00c000000000000) (.leaf 0x380e038010000000000))
      (.leaf 0x340580e00c010000000000)))) (.fork (.fork (.fork (.fork
      (.leaf 0x3403402004000000000000) (.leaf 0x2a07007010020040000000)) (.fork
      (.leaf 0x1803005008010000000000) (.leaf 0xb018010000000000))) (.fork (.fork
      (.leaf 0x60600500c000000000000) (.leaf 0xe007018010000000000))
      (.leaf 0xd0380c00c010000000000))) (.fork (.fork (.fork (.leaf 0x706006004000000000000)
      (.leaf 0x2c05008010000000000)) (.fork (.leaf 0x1c0340c008010000000000)
      (.leaf 0x38010000000000))) (.fork (.fork (.leaf 0x380580d00c000000000000)
      (.leaf 0xe00e014030000000000)) (.leaf 0x70340a018010000000000)))))) (.fork (.fork (.fork
      (.fork (.fork (.fork (.leaf 0x7003003000000000000000) (.leaf 0xe0340b018010000000000)) (.fork
      (.leaf 0xb02404008010000000000) (.leaf 0x380d02c070000000000))) (.fork (.fork
      (.leaf 0xd06806004000000000000) (.leaf 0x380d008010000000000)) (.fork
      (.leaf 0x180300600c010000000000) (.leaf 0x1c060040000000)))) (.fork (.fork (.fork
      (.leaf 0x707003004000000000000) (.leaf 0xe007004000000000000)) (.fork
      (.leaf 0x5803805008010000000000) (.leaf 0x1c030030000000000))) (.fork (.fork
      (.leaf 0xb0680500c000000000000) (.leaf 0x1c0e018010000000000))
      (.leaf 0x160580c00c010000000000)))) (.fork (.fork (.fork (.fork
      (.leaf 0x1c03002004000000000000) (.leaf 0x2a0340a014030000000000)) (.fork
      (.leaf 0xb03005008010000000000) (.leaf 0xc008010000000000))) (.fork (.fork
      (.leaf 0x580280500c000000000000) (.leaf 0x700e00c010000000000)) (.fork
      (.leaf 0x2c0340c00c010000000000) (.leaf 0x700000000000000000000)))) (.fork (.fork (.fork
      (.leaf 0x1603806004000000000000) (.leaf 0x2004008010000000000)) (.fork
      (.leaf 0x70300c008010000000000) (.leaf 0x701c060040000000))) (.fork (.fork
      (.leaf 0x380540c00c000000000000) (.leaf 0xe00a014030000000000))
      (.leaf 0x4501c0a018010000000000))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0xb0e007000000000000000) (.leaf 0x1a06829018010000000000)) (.fork
      (.leaf 0x4a01c05008010000000000) (.leaf 0x700e014020040000000))) (.fork (.fork
      (.leaf 0x130300300c000000000000) (.leaf 0x300c00c010000000000)) (.fork
      (.leaf 0xd0500600c010000000000) (.leaf 0x70040000000)))) (.fork (.fork (.fork
      (.leaf 0x1c02806004000000000000) (.leaf 0xd00c00c000000000000)) (.fork
      (.leaf 0xb0e007008010000000000) (.leaf 0xe014020040000000))) (.fork (.fork
      (.leaf 0x1c04c0c00c000000000000) (.leaf 0x10c0c00c030000000000))
      (.leaf 0x70301200c010000000000)))) (.fork (.fork (.fork (.fork
      (.leaf 0x1c01803004000000000000) (.leaf 0x3807007014020040000000)) (.fork
      (.leaf 0x703805008010000000000) (.leaf 0x7038010000000000))) (.fork (.fork
      (.leaf 0x2c0600500c000000000000) (.leaf 0x340a018010000000000))
      (.leaf 0x340380c00c010000000000))) (.fork (.fork (.fork (.leaf 0x5806006004000000000000)
      (.leaf 0x2c07008010000000000)) (.fork (.leaf 0x70580d008010000000000)
      (.leaf 0x2c070000000000))) (.fork (.fork (.leaf 0xd0341c00c000000000000)
      (.leaf 0x2c07030030000000000)) (.leaf 0x1c0340a018010000000000))))))

/-- A part of `graphs9`. -/
def graphs9_2 : Bank ℕ :=
  .fork graphs9_0 graphs9_1

/-- A part of `graphs9`. -/
def graphs9_3 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x3103801000000000000000)
      (.leaf 0x610340a018010000000000)) (.fork (.leaf 0x302004008010000000000)
      (.leaf 0x8c07030030000000000))) (.fork (.fork (.leaf 0x2606406004000000000000)
      (.leaf 0x140c008010000000000)) (.fork (.leaf 0x70300600c010000000000)
      (.leaf 0x1c020040000000)))) (.fork (.fork (.fork (.leaf 0x1c03003004000000000000)
      (.leaf 0x7003004000000000000)) (.fork (.leaf 0x2503805008010000000000)
      (.leaf 0x1c014030000000000))) (.fork (.fork (.leaf 0x830600500c000000000000)
      (.leaf 0x1840a018010000000000)) (.leaf 0x700380c00c010000000000)))) (.fork (.fork (.fork
      (.fork (.leaf 0x1a01402004000000000000) (.leaf 0xe0340c00c030000000000)) (.fork
      (.leaf 0x1402805008010000000000) (.leaf 0x1c0c018030040000000))) (.fork (.fork
      (.leaf 0x70700300c000000000000) (.leaf 0x480c00c010000000000)) (.fork
      (.leaf 0xe0700600c010000000000) (.leaf 0x30080100000)))) (.fork (.fork (.fork
      (.leaf 0xd002806004000000000000) (.leaf 0xd00d00c000000000000)) (.fork
      (.leaf 0x3801c0c008010000000000) (.leaf 0xc018030040000000))) (.fork (.fork
      (.leaf 0x4304c0c00c000000000000) (.leaf 0x1c0a014030000000000))
      (.leaf 0x702406018010000000000))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x2307003000000000000000) (.leaf 0x70700b018010000000000)) (.fork
      (.leaf 0x1a02404008010000000000) (.leaf 0xe007010020040000000))) (.fork (.fork
      (.leaf 0x4906806004000000000000) (.leaf 0x2c0600c010000000000)) (.fork
      (.leaf 0x2c0300600c010000000000) (.leaf 0x180500c0000000)))) (.fork (.fork (.fork
      (.leaf 0x2607003004000000000000) (.leaf 0x700300c000000000000)) (.fork
      (.leaf 0xb05805008010000000000) (.leaf 0x3010020040000000))) (.fork (.fork
      (.leaf 0x680680500c000000000000) (.leaf 0x1c07038010000000000))
      (.leaf 0x71480c00c010000000000)))) (.fork (.fork (.fork (.fork
      (.leaf 0x3203402004000000000000) (.leaf 0x1c02c07030030000000000)) (.fork
      (.leaf 0x1603005008010000000000) (.leaf 0x9018010000000000))) (.fork (.fork
      (.leaf 0x700380500c000000000000) (.leaf 0xa407018010000000000)) (.fork
      (.leaf 0x70380c00c010000000000) (.leaf 0x300c00000000000000000)))) (.fork (.fork (.fork
      (.leaf 0x606006004000000000000) (.leaf 0x2805008010000000000)) (.fork
      (.leaf 0xe0340c008010000000000) (.leaf 0x70180500c0000000))) (.fork (.fork
      (.leaf 0x510d00c00c000000000000) (.leaf 0x2c0e014030000000000))
      (.leaf 0x290300a018010000000000)))))) (.fork (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x3103003000000000000000) (.leaf 0x540a40a018010000000000)) (.fork
      (.leaf 0xa02404008010000000000) (.leaf 0x1c07070030000000000))) (.fork (.fork
      (.leaf 0x6806406004000000000000) (.leaf 0x10c0c008010000000000)) (.fork
      (.leaf 0x160300600c010000000000) (.leaf 0x18060040000000)))) (.fork (.fork (.fork
      (.leaf 0x3403803004000000000000) (.leaf 0x16006004000000000000)) (.fork
      (.leaf 0x5203805008010000000000) (.leaf 0x7030030000000000))) (.fork (.fork
      (.leaf 0x70680500c000000000000) (.leaf 0xe00b018010000000000))
      (.leaf 0xe0580c00c010000000000)))) (.fork (.fork (.fork (.fork
      (.leaf 0x1503002004000000000000) (.leaf 0xe0340a014030000000000)) (.fork
      (.leaf 0xa03005008010000000000) (.leaf 0x1901c000000000000))) (.fork (.fork
      (.leaf 0x520280500c000000000000) (.leaf 0x1c0e00c010000000000)) (.fork
      (.leaf 0x7001c0c00c010000000000) (.leaf 0x300000000000000000000)))) (.fork (.fork (.fork
      (.leaf 0x7002c06004000000000000) (.leaf 0x381901c000000000000)) (.fork
      (.leaf 0x30300c008010000000000) (.leaf 0x7018060040000000))) (.fork (.fork
      (.leaf 0x2c0540c00c000000000000) (.leaf 0xa80a014030000000000))
      (.leaf 0x2901c0a018010000000000))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x70e007000000000000000) (.leaf 0xe03829018010000000000)) (.fork
      (.leaf 0x3802c04008010000000000) (.leaf 0x540e014020040000000))) (.fork (.fork
      (.leaf 0x190580e004000000000000) (.leaf 0x1c0c00c010000000000)) (.fork
      (.leaf 0xb0500600c010000000000) (.leaf 0x60040000000)))) (.fork (.fork (.fork
      (.leaf 0x1502806004000000000000) (.leaf 0x540c00c000000000000)) (.fork
      (.leaf 0x1607005008010000000000) (.leaf 0xc014020040000000))) (.fork (.fork
      (.leaf 0x1304c0c00c000000000000) (.leaf 0x340c00c030000000000))
      (.leaf 0xe0700e00c010000000000)))) (.fork (.fork (.fork (.fork
      (.leaf 0x1c07002004000000000000) (.leaf 0x2a07007014020040000000)) (.fork
      (.leaf 0x8303005008010000000000) (.leaf 0x1a01c010000000000))) (.fork (.fork
      (.leaf 0x1a0600500c000000000000) (.leaf 0x300a018010000000000))
      (.leaf 0x2c0380c00c010000000000))) (.fork (.fork (.fork (.leaf 0x4906006004000000000000)
      (.leaf 0x7005008010000000000)) (.fork (.leaf 0x70380d008010000000000)
      (.leaf 0x70030000000000))) (.fork (.fork (.leaf 0x3801c1c00c000000000000)
      (.leaf 0x1c07030030000000000)) (.leaf 0x160340a018010000000000))))))

/-- A part of `graphs9`. -/
def graphs9_4 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x3801403000000000000000)
      (.leaf 0x290380a018010000000000)) (.fork (.leaf 0x602404008010000000000)
      (.leaf 0x1c0e034030000000000))) (.fork (.fork (.leaf 0x3806406004000000000000)
      (.leaf 0x300c008010000000000)) (.fork (.leaf 0xd0300600c010000000000)
      (.leaf 0x38030040000000)))) (.fork (.fork (.fork (.leaf 0x9103003004000000000000)
      (.leaf 0x6406004000000000000)) (.fork (.leaf 0x3803805008010000000000)
      (.leaf 0xb01c030000000000))) (.fork (.fork (.leaf 0xa40600500c000000000000)
      (.leaf 0x700b018010000000000)) (.leaf 0xb0580c00c010000000000)))) (.fork (.fork (.fork (.fork
      (.leaf 0x1103002004000000000000) (.leaf 0x70300a014030000000000)) (.fork
      (.leaf 0x1c02805008010000000000) (.leaf 0x700e01c030040000000))) (.fork (.fork
      (.leaf 0x130280500c000000000000) (.leaf 0x10c0c00c010000000000)) (.fork
      (.leaf 0x490700600c010000000000) (.leaf 0x0)))) (.fork (.fork (.fork
      (.leaf 0x5102c06004000000000000) (.leaf 0x341c00c000000000000)) (.fork
      (.leaf 0x5201c0c008010000000000) (.leaf 0x7028030040000000))) (.fork (.fork
      (.leaf 0x70540c00c000000000000) (.leaf 0x340a014030000000000))
      (.leaf 0xe02406018010000000000))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x2c07003000000000000000) (.leaf 0xe0700b018010000000000)) (.fork
      (.leaf 0x1c02c04008010000000000) (.leaf 0x1c0e014020040000000))) (.fork (.fork
      (.leaf 0x2c04c0e004000000000000) (.leaf 0x700600c010000000000)) (.fork
      (.leaf 0x830300600c010000000000) (.leaf 0x1c0700c0000000)))) (.fork (.fork (.fork
      (.leaf 0x1901806004000000000000) (.leaf 0xe00700c000000000000)) (.fork
      (.leaf 0xb07005008010000000000) (.leaf 0x6014020040000000))) (.fork (.fork
      (.leaf 0x7001c0c00c000000000000) (.leaf 0x1c0c00c030000000000))
      (.leaf 0x70700e00c010000000000)))) (.fork (.fork (.fork (.fork
      (.leaf 0x707002004000000000000) (.leaf 0x70e007010020040000000)) (.fork
      (.leaf 0x1a03005008010000000000) (.leaf 0xe018010000000000))) (.fork (.fork
      (.leaf 0x70600500c000000000000) (.leaf 0x140a018010000000000))
      (.leaf 0xe0380c00c010000000000))) (.fork (.fork (.fork (.leaf 0xb06006004000000000000)
      (.leaf 0x3405008010000000000)) (.fork (.leaf 0x430340c008010000000000)
      (.leaf 0x30030000000000))) (.fork (.fork (.leaf 0x701c1c00c000000000000)
      (.leaf 0x1c1c014030000000000)) (.leaf 0xd0340a018010000000000)))))) (.fork (.fork (.fork
      (.fork (.fork (.fork (.leaf 0x3203403000000000000000) (.leaf 0x160340b018010000000000))
      (.fork (.leaf 0xe02404008010000000000) (.leaf 0x1c07010020040000000))) (.fork (.fork
      (.leaf 0x1906806004000000000000) (.leaf 0x580d008010000000000)) (.fork
      (.leaf 0x1a0300600c010000000000) (.leaf 0x38070040000000)))) (.fork (.fork (.fork
      (.leaf 0xe07003004000000000000) (.leaf 0x4c0e004000000000000)) (.fork
      (.leaf 0x7003805008010000000000) (.leaf 0xe034030000000000))) (.fork (.fork
      (.leaf 0x1c0680500c000000000000) (.leaf 0x380e018010000000000))
      (.leaf 0x430580c00c010000000000)))) (.fork (.fork (.fork (.fork
      (.leaf 0x9103002004000000000000) (.leaf 0x70700a014030000000000)) (.fork
      (.leaf 0xd03005008010000000000) (.leaf 0xd008010000000000))) (.fork (.fork
      (.leaf 0x700280500c000000000000) (.leaf 0xd00e00c010000000000)) (.fork
      (.leaf 0x520340c00c010000000000) (.leaf 0x200400000000000000000)))) (.fork (.fork (.fork
      (.leaf 0x5103806004000000000000) (.leaf 0x2404008010000000000)) (.fork
      (.leaf 0xd0300c008010000000000) (.leaf 0xe01c060040000000))) (.fork (.fork
      (.leaf 0x700540c00c000000000000) (.leaf 0x1c00a014030000000000))
      (.leaf 0x70300a018010000000000))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x1801002004000000000000) (.leaf 0xd06807038010000000000)) (.fork
      (.leaf 0x702805008010000000000) (.leaf 0x1c1c01c020040000000))) (.fork (.fork
      (.leaf 0x1c0300300c000000000000) (.leaf 0x340c00c010000000000)) (.fork
      (.leaf 0x70700600c010000000000) (.leaf 0x700c0000000)))) (.fork (.fork (.fork
      (.leaf 0x5102806004000000000000) (.leaf 0x1c00c00c000000000000)) (.fork
      (.leaf 0x701c0c008010000000000) (.leaf 0x1c01c020040000000))) (.fork (.fork
      (.leaf 0x2c04c0c00c000000000000) (.leaf 0x2c06014030000000000))
      (.leaf 0xc0301200c010000000000)))) (.fork (.fork (.fork (.fork
      (.leaf 0x1303003004000000000000) (.leaf 0xe007000000000000000)) (.fork
      (.leaf 0xb03805008010000000000) (.leaf 0xe038010000000000))) (.fork (.fork
      (.leaf 0x380600500c000000000000) (.leaf 0x380a018010000000000))
      (.leaf 0x430380c00c010000000000))) (.fork (.fork (.fork (.leaf 0xc106006004000000000000)
      (.leaf 0xe007008010000000000)) (.fork (.leaf 0x160580d008010000000000)
      (.leaf 0x10020040000000))) (.fork (.fork (.leaf 0x1c0701c00c000000000000)
      (.leaf 0x3407030030000000000)) (.leaf 0x290340a018010000000000))))))

/-- A part of `graphs9`. -/
def graphs9_5 : Bank ℕ :=
  .fork graphs9_3 graphs9_4

/-- A part of `graphs9`. -/
def graphs9_6 : Bank ℕ :=
  .fork graphs9_2 graphs9_5

/-- The graphs on 9 vertices. -/
def graphs9 : Bank ℕ :=
  graphs9_6

/-- A part of `graphs10`. -/
def graphs10_0 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x1c00e00400000000000000000)
      (.leaf 0x4304c0c00c000000000000)) (.leaf 0x380d06806004000000000000)) (.fork (.fork
      (.leaf 0x1c00e03402004000000000000) (.leaf 0x1c0a014030000000000))
      (.leaf 0xa41c02805008010000000000))) (.fork (.fork (.fork (.leaf 0xa82507003000000000000000)
      (.leaf 0x702406018010000000000)) (.leaf 0x540e0680500c000000000000)) (.fork
      (.leaf 0x1c1102806004000000000000) (.leaf 0x701a02406018010000000000)))) (.fork (.fork (.fork
      (.fork (.leaf 0x703203801000000000000000) (.leaf 0x3801c0c008010000000000))
      (.leaf 0x340140280500c000000000000)) (.fork (.fork (.leaf 0x20c1603003004000000000000)
      (.leaf 0xc018030040000000)) (.leaf 0xa43803805008010000000000))) (.fork (.fork (.fork
      (.leaf 0x4141801402004000000000000) (.leaf 0xd00d00c000000000000))
      (.leaf 0x1c0e02404008010000000000)) (.fork (.leaf 0x2c05102806004000000000000)
      (.leaf 0xd002806004000000000000))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x841801801000000000000000) (.leaf 0x1402805008010000000000))
      (.leaf 0x1c1c0300300c000000000000)) (.fork (.fork (.leaf 0x4181801803004000000000000)
      (.leaf 0x1c0c018030040000000)) (.leaf 0x1c1803005008010000000000))) (.fork (.fork (.fork
      (.leaf 0x981901002004000000000000) (.leaf 0xe0340c00c030000000000))
      (.leaf 0xd01a0540c00c000000000000)) (.fork (.leaf 0x2c1502806004000000000000)
      (.leaf 0x1a01402004000000000000)))) (.fork (.fork (.fork (.fork
      (.leaf 0x1a01503003000000000000000) (.leaf 0xe0700600c010000000000))
      (.leaf 0x2180e0600500c000000000000)) (.fork (.fork (.leaf 0x1c00e07003004000000000000)
      (.leaf 0x30080100000)) (.leaf 0xe03410c0c008010000000000))) (.fork (.fork (.fork
      (.leaf 0x1c01303002004000000000000) (.leaf 0x480c00c010000000000))
      (.leaf 0x1c3402c04008010000000000)) (.fork (.leaf 0x580e06006004000000000000)
      (.leaf 0x70700300c000000000000)))))) (.fork (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x941c00801000000000000000) (.leaf 0x302004008010000000000))
      (.leaf 0xb02c04c0e004000000000000)) (.fork (.fork (.leaf 0x2440c01803004000000000000)
      (.leaf 0x8c07030030000000000)) (.leaf 0x1a00b03005008010000000000))) (.fork (.fork (.fork
      (.leaf 0x580901002004000000000000) (.leaf 0x610340a018010000000000))
      (.leaf 0x541c04c0c00c000000000000)) (.fork (.leaf 0x1c1402806004000000000000)
      (.leaf 0x3103801000000000000000)))) (.fork (.fork (.fork (.fork
      (.leaf 0x8c1a01403000000000000000) (.leaf 0x70300600c010000000000))
      (.leaf 0x2c580280500c000000000000)) (.fork (.fork (.leaf 0x2442603003004000000000000)
      (.leaf 0x1c020040000000)) (.leaf 0x343801c0c008010000000000))) (.fork (.fork (.fork
      (.leaf 0xa81c01402004000000000000) (.leaf 0x140c008010000000000))
      (.leaf 0x1c1a02404008010000000000)) (.fork (.leaf 0x1a00706006004000000000000)
      (.leaf 0x2606406004000000000000))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x2a01a01801000000000000000) (.leaf 0x2503805008010000000000))
      (.leaf 0x1c140280500c000000000000)) (.fork (.fork (.leaf 0x3400703003004000000000000)
      (.leaf 0x1c014030000000000)) (.leaf 0x2c1c03005008010000000000))) (.fork (.fork (.fork
      (.leaf 0x1c00e01402004000000000000) (.leaf 0x7003004000000000000))
      (.leaf 0x381a0540d00c000000000000)) (.fork (.leaf 0x2c01502806004000000000000)
      (.leaf 0x1c03003004000000000000)))) (.fork (.fork (.fork (.fork
      (.leaf 0x1503103003000000000000000) (.leaf 0x700380c00c010000000000))
      (.leaf 0x2181a0600500c000000000000)) (.fork (.leaf 0x601801806004000000000000)
      (.leaf 0xe01c0300600c010000000000))) (.fork (.fork (.fork (.leaf 0x1c1503002004000000000000)
      (.leaf 0x1840a018010000000000)) (.leaf 0x1a00d02805008010000000000)) (.fork
      (.leaf 0x1240e06406004000000000000) (.leaf 0x830600500c000000000000))))))

/-- A part of `graphs10`. -/
def graphs10_1 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0xe00500801000000000000000)
      (.leaf 0x510d00c00c000000000000)) (.leaf 0x1c1c06806004000000000000)) (.fork (.fork
      (.leaf 0xc80d07002004000000000000) (.leaf 0x2c0e014030000000000))
      (.leaf 0x1281c02c05008010000000000))) (.fork (.fork (.fork (.leaf 0xe0070e007000000000000000)
      (.leaf 0x290300a018010000000000)) (.leaf 0x1c1a0b00500c000000000000)) (.fork
      (.leaf 0xc81102806004000000000000) (.leaf 0x1c01c01c0a018010000000000)))) (.fork (.fork
      (.fork (.fork (.leaf 0xa81801403000000000000000) (.leaf 0xe0340c008010000000000))
      (.leaf 0xb01c0280500c000000000000)) (.fork (.fork (.leaf 0x381c03003004000000000000)
      (.leaf 0x70180500c0000000)) (.leaf 0x942c06807008010000000000))) (.fork (.fork (.fork
      (.leaf 0x1241a01402004000000000000) (.leaf 0x2805008010000000000))
      (.leaf 0x1c00e02404008010000000000)) (.fork (.leaf 0x1243402c06004000000000000)
      (.leaf 0x606006004000000000000))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x1881901801000000000000000) (.leaf 0x1603005008010000000000))
      (.leaf 0x1c180180500c000000000000)) (.fork (.fork (.leaf 0xe01c01803004000000000000)
      (.leaf 0x9018010000000000)) (.leaf 0x681a03005008010000000000))) (.fork (.fork (.fork
      (.leaf 0x4c0c01402004000000000000) (.leaf 0x1c02c07030030000000000))
      (.leaf 0x34190d00c00c000000000000)) (.fork (.leaf 0x1241502806004000000000000)
      (.leaf 0x3203402004000000000000)))) (.fork (.fork (.fork (.fork
      (.leaf 0x3403003003000000000000000) (.leaf 0x70380c00c010000000000))
      (.leaf 0x681a0600500c000000000000)) (.fork (.fork (.leaf 0x701c08803004000000000000)
      (.leaf 0xc0300000000000000000000)) (.leaf 0x341a0300600c010000000000))) (.fork (.fork (.fork
      (.leaf 0x2c1403002004000000000000) (.leaf 0xa407018010000000000))
      (.leaf 0x2c3802c04008010000000000)) (.fork (.leaf 0x2884906006004000000000000)
      (.leaf 0x700380500c000000000000)))))) (.fork (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x981c00c01000000000000000) (.leaf 0x1a02404008010000000000))
      (.leaf 0x2c140300300c000000000000)) (.fork (.fork (.leaf 0x701801803004000000000000)
      (.leaf 0xe007010020040000000)) (.leaf 0x2840e03005008010000000000))) (.fork (.fork (.fork
      (.leaf 0x1c1801002004000000000000) (.leaf 0x70700b018010000000000))
      (.leaf 0x2c160540c00c000000000000)) (.fork (.leaf 0x2141402806004000000000000)
      (.leaf 0x2307003000000000000000)))) (.fork (.fork (.fork (.fork
      (.leaf 0x3203801403000000000000000) (.leaf 0x2c0300600c010000000000))
      (.leaf 0x4c0e0600500c000000000000)) (.fork (.fork (.leaf 0x4c9203003004000000000000)
      (.leaf 0x180500c0000000)) (.leaf 0x304070300c008010000000000))) (.fork (.fork (.fork
      (.leaf 0x4c0c03002004000000000000) (.leaf 0x2c0600c010000000000))
      (.leaf 0x380d02c04008010000000000)) (.fork (.leaf 0xd00b06006004000000000000)
      (.leaf 0x4906806004000000000000))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x1c00703801000000000000000) (.leaf 0xb05805008010000000000))
      (.leaf 0xd0140280500c000000000000)) (.fork (.fork (.leaf 0x2c1603003004000000000000)
      (.leaf 0x3010020040000000)) (.leaf 0xa43403805008010000000000))) (.fork (.fork (.fork
      (.leaf 0x601801402004000000000000) (.leaf 0x700300c000000000000))
      (.leaf 0x1c0702004008010000000000)) (.fork (.leaf 0x1241c02806004000000000000)
      (.leaf 0x2607003004000000000000)))) (.fork (.fork (.fork (.fork
      (.leaf 0x1303203403000000000000000) (.leaf 0x71480c00c010000000000))
      (.leaf 0x3082c0600500c000000000000)) (.fork (.leaf 0x981901806004000000000000)
      (.leaf 0x383801c0c00c010000000000))) (.fork (.fork (.fork (.leaf 0x2481503002004000000000000)
      (.leaf 0x1c07038010000000000)) (.leaf 0x2841602805008010000000000)) (.fork
      (.leaf 0x982a06406004000000000000) (.leaf 0x680680500c000000000000))))))

/-- A part of `graphs10`. -/
def graphs10_2 : Bank ℕ :=
  .fork graphs10_0 graphs10_1

/-- A part of `graphs10`. -/
def graphs10_3 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x3801c00c00000000000000000)
      (.leaf 0x2c0540c00c000000000000)) (.leaf 0x1440d06806004000000000000)) (.fork (.fork
      (.leaf 0xc82603402004000000000000) (.leaf 0xa80a014030000000000))
      (.leaf 0x2501c02805008010000000000))) (.fork (.fork (.fork (.leaf 0xc42c07003000000000000000)
      (.leaf 0x2901c0a018010000000000)) (.leaf 0x681c0680500c000000000000)) (.fork
      (.leaf 0x4c1102806004000000000000) (.leaf 0x1a01a02406018010000000000)))) (.fork (.fork
      (.fork (.fork (.leaf 0xb01c00c03000000000000000) (.leaf 0x30300c008010000000000))
      (.leaf 0x1c1c0280500c000000000000)) (.fork (.fork (.leaf 0x3401603003004000000000000)
      (.leaf 0x7018060040000000)) (.leaf 0xa00a05005008010000000000))) (.fork (.fork (.fork
      (.leaf 0x2c1a01402004000000000000) (.leaf 0x381901c000000000000))
      (.leaf 0x940e02404008010000000000)) (.fork (.leaf 0x2505802806004000000000000)
      (.leaf 0x7002c06004000000000000))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x2841801801000000000000000) (.leaf 0xa03005008010000000000))
      (.leaf 0x20c1c0300300c000000000000)) (.fork (.fork (.leaf 0x1c1c01803004000000000000)
      (.leaf 0x1901c000000000000)) (.leaf 0x2c1a03005008010000000000))) (.fork (.fork (.fork
      (.leaf 0x540a01402004000000000000) (.leaf 0xe0340a014030000000000))
      (.leaf 0x340b0d00c00c000000000000)) (.fork (.leaf 0x581502806004000000000000)
      (.leaf 0x1503002004000000000000)))) (.fork (.fork (.fork (.fork
      (.leaf 0x1c3003003000000000000000) (.leaf 0x7001c0c00c010000000000))
      (.leaf 0x2c1a0600500c000000000000)) (.fork (.fork (.leaf 0x4c0c08803004000000000000)
      (.leaf 0xc0000000000000000000000)) (.leaf 0xe0340380d008010000000000))) (.fork (.fork (.fork
      (.leaf 0x3801303002004000000000000) (.leaf 0x1c0e00c010000000000))
      (.leaf 0x10c3402c04008010000000000)) (.fork (.leaf 0x1600e06006004000000000000)
      (.leaf 0x520280500c000000000000)))))) (.fork (.fork (.fork (.fork (.fork (.fork
      (.leaf 0xd00c00c01000000000000000) (.leaf 0xa02404008010000000000))
      (.leaf 0x4c0c0300300c000000000000)) (.fork (.fork (.leaf 0x341801803004000000000000)
      (.leaf 0x1c07070030000000000)) (.leaf 0x3800b03005008010000000000))) (.fork (.fork (.fork
      (.leaf 0x4c0b01002004000000000000) (.leaf 0x540a40a018010000000000))
      (.leaf 0x380b0540c00c000000000000)) (.fork (.leaf 0x601402806004000000000000)
      (.leaf 0x3103003000000000000000)))) (.fork (.fork (.fork (.fork
      (.leaf 0x383801403000000000000000) (.leaf 0x160300600c010000000000))
      (.leaf 0x290070600500c000000000000)) (.fork (.fork (.leaf 0x20c3203003004000000000000)
      (.leaf 0x18060040000000)) (.leaf 0x2c070300c008010000000000))) (.fork (.fork (.fork
      (.leaf 0x2a01c01402004000000000000) (.leaf 0x10c0c008010000000000))
      (.leaf 0x681a02404008010000000000)) (.fork (.leaf 0x3800706006004000000000000)
      (.leaf 0x6806406004000000000000))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x643801801000000000000000) (.leaf 0x5203805008010000000000))
      (.leaf 0x60140280500c000000000000)) (.fork (.fork (.leaf 0x2c00e03003004000000000000)
      (.leaf 0x7030030000000000)) (.leaf 0x381a03405008010000000000))) (.fork (.fork (.fork
      (.leaf 0x281801402004000000000000) (.leaf 0x16006004000000000000))
      (.leaf 0x64070701c00c000000000000)) (.fork (.leaf 0x1c1c02806004000000000000)
      (.leaf 0x3403803004000000000000)))) (.fork (.fork (.fork (.fork
      (.leaf 0x3403103003000000000000000) (.leaf 0xe0580c00c010000000000))
      (.leaf 0x642c0600500c000000000000)) (.fork (.leaf 0x4181801806004000000000000)
      (.leaf 0xe01c0380700c010000000000))) (.fork (.fork (.fork (.leaf 0xc81503002004000000000000)
      (.leaf 0xe00b018010000000000)) (.leaf 0x341602805008010000000000)) (.fork
      (.leaf 0x982606406004000000000000) (.leaf 0x70680500c000000000000))))))

/-- A part of `graphs10`. -/
def graphs10_4 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x4c00c00801000000000000000)
      (.leaf 0x3801c1c00c000000000000)) (.leaf 0x380e16006004000000000000)) (.fork (.fork
      (.leaf 0x580c01803004000000000000) (.leaf 0x1c07030030000000000))
      (.leaf 0xb02c02c05008010000000000))) (.fork (.fork (.fork (.leaf 0x440801002004000000000000)
      (.leaf 0x160340a018010000000000)) (.leaf 0xb00d04c0c00c000000000000)) (.fork
      (.leaf 0x1601102806004000000000000) (.leaf 0x701602c29018010000000000)))) (.fork (.fork
      (.fork (.fork (.leaf 0x3801801403000000000000000) (.leaf 0x70380d008010000000000))
      (.leaf 0x1c01c0280500c000000000000)) (.fork (.fork (.leaf 0x20c1c03003004000000000000)
      (.leaf 0x70030000000000)) (.leaf 0x10c3401c0c008010000000000))) (.fork (.fork (.fork
      (.leaf 0x1c1c01402004000000000000) (.leaf 0x7005008010000000000))
      (.leaf 0x2c00e02404008010000000000)) (.fork (.leaf 0x980706006004000000000000)
      (.leaf 0x4906006004000000000000))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x941a01801000000000000000) (.leaf 0x8303005008010000000000))
      (.leaf 0x490180180500c000000000000)) (.fork (.fork (.leaf 0x3201c01803004000000000000)
      (.leaf 0x1a01c010000000000)) (.leaf 0xb01a03005008010000000000))) (.fork (.fork (.fork
      (.leaf 0xe00c01402004000000000000) (.leaf 0x2a07007014020040000000))
      (.leaf 0x383801c0d00c000000000000)) (.fork (.leaf 0x1c01502806004000000000000)
      (.leaf 0x1c07002004000000000000)))) (.fork (.fork (.fork (.fork
      (.leaf 0x703103003000000000000000) (.leaf 0x2c0380c00c010000000000))
      (.leaf 0x1601a0600500c000000000000)) (.fork (.leaf 0xe00901806004000000000000)
      (.leaf 0x1241a0300600c010000000000))) (.fork (.fork (.fork (.leaf 0x701403002004000000000000)
      (.leaf 0x300a018010000000000)) (.leaf 0x1c03801c05008010000000000)) (.fork
      (.leaf 0x2c0e06406004000000000000) (.leaf 0x1a0600500c000000000000)))))) (.fork (.fork (.fork
      (.fork (.fork (.fork (.leaf 0xc40a01801000000000000000) (.leaf 0x3802c04008010000000000))
      (.leaf 0x70140300300c000000000000)) (.fork (.fork (.leaf 0xb01801803004000000000000)
      (.leaf 0x540e014020040000000)) (.leaf 0x1481603005008010000000000))) (.fork (.fork (.fork
      (.leaf 0x641801002004000000000000) (.leaf 0xe03829018010000000000))
      (.leaf 0x4c1a0540c00c000000000000)) (.fork (.leaf 0x3401402806004000000000000)
      (.leaf 0x70e007000000000000000)))) (.fork (.fork (.fork (.fork
      (.leaf 0xb01303003000000000000000) (.leaf 0xb0500600c010000000000))
      (.leaf 0xe00e0600500c000000000000)) (.fork (.fork (.leaf 0x2c3403803004000000000000)
      (.leaf 0x60040000000)) (.leaf 0x148160340c008010000000000))) (.fork (.fork (.fork
      (.leaf 0x2c00d03002004000000000000) (.leaf 0x1c0c00c010000000000))
      (.leaf 0x341c02c04008010000000000)) (.fork (.leaf 0x3040b06006004000000000000)
      (.leaf 0x190580e004000000000000))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0xa41603801000000000000000) (.leaf 0x1607005008010000000000))
      (.leaf 0x244140280500c000000000000)) (.fork (.fork (.leaf 0x1301603003004000000000000)
      (.leaf 0xc014020040000000)) (.leaf 0x583803805008010000000000))) (.fork (.fork (.fork
      (.leaf 0x901801402004000000000000) (.leaf 0x540c00c000000000000))
      (.leaf 0x1c00702004008010000000000)) (.fork (.leaf 0x2c5102806004000000000000)
      (.leaf 0x1502806004000000000000)))) (.fork (.fork (.fork (.fork
      (.leaf 0x8c1c07003000000000000000) (.leaf 0xe0700e00c010000000000))
      (.leaf 0x218380600500c000000000000)) (.fork (.leaf 0x4c0d02806004000000000000)
      (.leaf 0xd00e1480c00c010000000000))) (.fork (.fork (.fork (.leaf 0x4c1c03002004000000000000)
      (.leaf 0x340c00c030000000000)) (.leaf 0x381c02805008010000000000)) (.fork
      (.leaf 0x643806406004000000000000) (.leaf 0x1304c0c00c000000000000))))))

/-- A part of `graphs10`. -/
def graphs10_5 : Bank ℕ :=
  .fork graphs10_3 graphs10_4

/-- A part of `graphs10`. -/
def graphs10_6 : Bank ℕ :=
  .fork graphs10_2 graphs10_5

/-- A part of `graphs10`. -/
def graphs10_7 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x1841c00c00000000000000000)
      (.leaf 0x70540c00c000000000000)) (.leaf 0x980d06806004000000000000)) (.fork (.fork
      (.leaf 0xe01603402004000000000000) (.leaf 0x340a014030000000000))
      (.leaf 0xd01c02805008010000000000))) (.fork (.fork (.fork (.leaf 0x1a02507003000000000000000)
      (.leaf 0xe02406018010000000000)) (.leaf 0x1c1c0680500c000000000000)) (.fork
      (.leaf 0x341102806004000000000000) (.leaf 0xe01a02406018010000000000)))) (.fork (.fork (.fork
      (.fork (.leaf 0x4c00c00c03000000000000000) (.leaf 0x5201c0c008010000000000))
      (.leaf 0x604140280500c000000000000)) (.fork (.fork (.leaf 0x2881603003004000000000000)
      (.leaf 0x7028030040000000)) (.leaf 0x2c0a05005008010000000000))) (.fork (.fork (.fork
      (.leaf 0x4901801402004000000000000) (.leaf 0x341c00c000000000000))
      (.leaf 0x380e02404008010000000000)) (.fork (.leaf 0x385802806004000000000000)
      (.leaf 0x5102c06004000000000000))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x981801801000000000000000) (.leaf 0x1c02805008010000000000))
      (.leaf 0x4c1c0300300c000000000000)) (.fork (.fork (.leaf 0x4901801803004000000000000)
      (.leaf 0x700e01c030040000000)) (.leaf 0x341803005008010000000000))) (.fork (.fork (.fork
      (.leaf 0xe01901002004000000000000) (.leaf 0x70300a014030000000000))
      (.leaf 0x1c130b00c00c000000000000)) (.fork (.leaf 0x381502806004000000000000)
      (.leaf 0x1103002004000000000000)))) (.fork (.fork (.fork (.fork
      (.leaf 0x3801503003000000000000000) (.leaf 0x490700600c010000000000))
      (.leaf 0x3800e0600500c000000000000)) (.fork (.fork (.leaf 0x1c2607003004000000000000)
      (.leaf 0x0)) (.leaf 0x2c340380d008010000000000))) (.fork (.fork (.fork
      (.leaf 0x2881303002004000000000000) (.leaf 0x10c0c00c010000000000))
      (.leaf 0x683402c04008010000000000)) (.fork (.leaf 0x1240e06006004000000000000)
      (.leaf 0x130280500c000000000000)))))) (.fork (.fork (.fork (.fork (.fork (.fork
      (.leaf 0xe00600c01000000000000000) (.leaf 0x602404008010000000000))
      (.leaf 0x38190580e004000000000000)) (.fork (.fork (.leaf 0x1c1801803004000000000000)
      (.leaf 0x1c0e034030000000000)) (.leaf 0x2c00b03005008010000000000))) (.fork (.fork (.fork
      (.leaf 0x680901002004000000000000) (.leaf 0x290380a018010000000000))
      (.leaf 0xd01c04c0c00c000000000000)) (.fork (.leaf 0x341402806004000000000000)
      (.leaf 0x3801403000000000000000)))) (.fork (.fork (.fork (.fork
      (.leaf 0x3801a01403000000000000000) (.leaf 0xd0300600c010000000000))
      (.leaf 0x290580280500c000000000000)) (.fork (.fork (.leaf 0x343203003004000000000000)
      (.leaf 0x38030040000000)) (.leaf 0x10c3801c0c008010000000000))) (.fork (.fork (.fork
      (.leaf 0x2281c01402004000000000000) (.leaf 0x300c008010000000000))
      (.leaf 0x341a02404008010000000000)) (.fork (.leaf 0x2180706006004000000000000)
      (.leaf 0x3806406004000000000000))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x2c3801801000000000000000) (.leaf 0x3803805008010000000000))
      (.leaf 0x34140280500c000000000000)) (.fork (.fork (.leaf 0x3400d03003004000000000000)
      (.leaf 0xb01c030000000000)) (.leaf 0x1601c03005008010000000000))) (.fork (.fork (.fork
      (.leaf 0x181801402004000000000000) (.leaf 0x6406004000000000000))
      (.leaf 0x64160341c00c000000000000)) (.fork (.leaf 0x3401502806004000000000000)
      (.leaf 0x9103003004000000000000)))) (.fork (.fork (.fork (.fork
      (.leaf 0x20c3103003000000000000000) (.leaf 0xb0580c00c010000000000))
      (.leaf 0x3081a0600500c000000000000)) (.fork (.leaf 0x681801806004000000000000)
      (.leaf 0x1a01c0300600c010000000000))) (.fork (.fork (.fork (.leaf 0x681503002004000000000000)
      (.leaf 0x700b018010000000000)) (.leaf 0x2c00d02805008010000000000)) (.fork
      (.leaf 0x1c00e06406004000000000000) (.leaf 0xa40600500c000000000000))))))

/-- A part of `graphs10`. -/
def graphs10_8 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0xc40c00801000000000000000)
      (.leaf 0x701c1c00c000000000000)) (.leaf 0x681c06806004000000000000)) (.fork (.fork
      (.leaf 0x4c0c01803004000000000000) (.leaf 0x1c1c014030000000000))
      (.leaf 0x1601c02c05008010000000000))) (.fork (.fork (.fork (.leaf 0xd00b0e007000000000000000)
      (.leaf 0xd0340a018010000000000)) (.leaf 0xb01c02c0700c000000000000)) (.fork
      (.leaf 0x1241102806004000000000000) (.leaf 0x1141c0a40a018010000000000)))) (.fork (.fork
      (.fork (.fork (.leaf 0x1901801403000000000000000) (.leaf 0x430340c008010000000000))
      (.leaf 0x1481c0280500c000000000000)) (.fork (.fork (.leaf 0x701c03003004000000000000)
      (.leaf 0x30030000000000)) (.leaf 0x1841a01c0c008010000000000))) (.fork (.fork (.fork
      (.leaf 0x1601a01402004000000000000) (.leaf 0x3405008010000000000))
      (.leaf 0x2480e02404008010000000000)) (.fork (.leaf 0x541303806004000000000000)
      (.leaf 0xb06006004000000000000))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x2841901801000000000000000) (.leaf 0x1a03005008010000000000))
      (.leaf 0xb0180180500c000000000000)) (.fork (.fork (.leaf 0x2241c01803004000000000000)
      (.leaf 0xe018010000000000)) (.leaf 0x941a03005008010000000000))) (.fork (.fork (.fork
      (.leaf 0x640c01402004000000000000) (.leaf 0x70e007010020040000000))
      (.leaf 0x64190d00c00c000000000000)) (.fork (.leaf 0x1601502806004000000000000)
      (.leaf 0x707002004000000000000)))) (.fork (.fork (.fork (.fork
      (.leaf 0x383103003000000000000000) (.leaf 0xe0380c00c010000000000))
      (.leaf 0xe01a0600500c000000000000)) (.fork (.leaf 0x580901806004000000000000)
      (.leaf 0xd01a0300600c010000000000))) (.fork (.fork (.fork (.leaf 0x601403002004000000000000)
      (.leaf 0x140a018010000000000)) (.leaf 0x683802c04008010000000000)) (.fork
      (.leaf 0x2185806006004000000000000) (.leaf 0x70600500c000000000000)))))) (.fork (.fork (.fork
      (.fork (.fork (.fork (.leaf 0x1881c00c01000000000000000) (.leaf 0x1c02c04008010000000000))
      (.leaf 0x60140300300c000000000000)) (.fork (.fork (.leaf 0x981801803004000000000000)
      (.leaf 0x1c0e014020040000000)) (.leaf 0x2c1603005008010000000000))) (.fork (.fork (.fork
      (.leaf 0x2c1801002004000000000000) (.leaf 0xe0700b018010000000000))
      (.leaf 0x10c160540c00c000000000000)) (.fork (.leaf 0x2501402806004000000000000)
      (.leaf 0x2c07003000000000000000)))) (.fork (.fork (.fork (.fork
      (.leaf 0x2c00703003000000000000000) (.leaf 0x830300600c010000000000))
      (.leaf 0x640e0600500c000000000000)) (.fork (.fork (.leaf 0x1c09203003004000000000000)
      (.leaf 0x1c0700c0000000)) (.leaf 0x68160340c008010000000000))) (.fork (.fork (.fork
      (.leaf 0x2440d03002004000000000000) (.leaf 0x700600c010000000000))
      (.leaf 0x1c1c02c04008010000000000)) (.fork (.leaf 0x1440b06006004000000000000)
      (.leaf 0x2c04c0e004000000000000))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x1901303801000000000000000) (.leaf 0xb07005008010000000000))
      (.leaf 0x1a0140280500c000000000000)) (.fork (.fork (.leaf 0x381603003004000000000000)
      (.leaf 0x6014020040000000)) (.leaf 0x1c03403805008010000000000))) (.fork (.fork (.fork
      (.leaf 0x681801402004000000000000) (.leaf 0xe00700c000000000000))
      (.leaf 0x580702004008010000000000)) (.fork (.leaf 0x3041c02806004000000000000)
      (.leaf 0x1901806004000000000000)))) (.fork (.fork (.fork (.fork
      (.leaf 0x8c0707003000000000000000) (.leaf 0x70700e00c010000000000))
      (.leaf 0x160380600500c000000000000)) (.fork (.leaf 0x580c02806004000000000000)
      (.leaf 0x1481c0380c00c010000000000))) (.fork (.fork (.fork
      (.leaf 0x2c01503002004000000000000) (.leaf 0x1c0c00c030000000000))
      (.leaf 0x2c1c02805008010000000000)) (.fork (.leaf 0x1a02a06406004000000000000)
      (.leaf 0x7001c0c00c000000000000))))))

/-- A part of `graphs10`. -/
def graphs10_9 : Bank ℕ :=
  .fork graphs10_7 graphs10_8

/-- A part of `graphs10`. -/
def graphs10_10 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x1243801c00000000000000000)
      (.leaf 0x700540c00c000000000000)) (.leaf 0x681906806004000000000000)) (.fork (.fork
      (.leaf 0x1a00707002004000000000000) (.leaf 0x1c00a014030000000000))
      (.leaf 0x2901c02805008010000000000))) (.fork (.fork (.fork (.leaf 0xd02a06407000000000000000)
      (.leaf 0x70300a018010000000000)) (.leaf 0xe01c0680500c000000000000)) (.fork
      (.leaf 0x581102806004000000000000) (.leaf 0xe01c01c0a018010000000000)))) (.fork (.fork (.fork
      (.fork (.leaf 0xd00a01403000000000000000) (.leaf 0xd0300c008010000000000))
      (.leaf 0x4c1c0280500c000000000000)) (.fork (.fork (.leaf 0x1c1c03003004000000000000)
      (.leaf 0xe01c060040000000)) (.leaf 0x1600e07005008010000000000))) (.fork (.fork (.fork
      (.leaf 0xb01a01402004000000000000) (.leaf 0x2404008010000000000))
      (.leaf 0xb00e02404008010000000000)) (.fork (.leaf 0x981502c06004000000000000)
      (.leaf 0x5103806004000000000000))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x6801801801000000000000000) (.leaf 0xd03005008010000000000))
      (.leaf 0x1c1c0700300c000000000000)) (.fork (.fork (.leaf 0x381c01803004000000000000)
      (.leaf 0xd008010000000000)) (.leaf 0x381a03005008010000000000))) (.fork (.fork (.fork
      (.leaf 0xd00a01402004000000000000) (.leaf 0x70700a014030000000000))
      (.leaf 0x10c130d00c00c000000000000)) (.fork (.leaf 0xa81502806004000000000000)
      (.leaf 0x9103002004000000000000)))) (.fork (.fork (.fork (.fork
      (.leaf 0x1303003003000000000000000) (.leaf 0x520340c00c010000000000))
      (.leaf 0x381a0600500c000000000000)) (.fork (.fork (.leaf 0x4440c08803004000000000000)
      (.leaf 0x80100000000000000000000)) (.leaf 0x2c180300600c010000000000))) (.fork (.fork (.fork
      (.leaf 0x1c1403002004000000000000) (.leaf 0xd00e00c010000000000))
      (.leaf 0x1c03402c04008010000000000)) (.fork (.leaf 0x3040e06006004000000000000)
      (.leaf 0x700280500c000000000000)))))) (.fork (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x1c00e00c01000000000000000) (.leaf 0xe02404008010000000000))
      (.leaf 0x2480d0300300c000000000000)) (.fork (.fork (.leaf 0x641801803004000000000000)
      (.leaf 0x1c07010020040000000)) (.leaf 0x20c0e03005008010000000000))) (.fork (.fork (.fork
      (.leaf 0x1c00b01002004000000000000) (.leaf 0x160340b018010000000000))
      (.leaf 0x1480b0540c00c000000000000)) (.fork (.leaf 0x681402806004000000000000)
      (.leaf 0x3203403000000000000000)))) (.fork (.fork (.fork (.fork
      (.leaf 0xe03801403000000000000000) (.leaf 0x1a0300600c010000000000))
      (.leaf 0x2c0e0600500c000000000000)) (.fork (.fork (.leaf 0x2883203003004000000000000)
      (.leaf 0x38070040000000)) (.leaf 0xe0070300c008010000000000))) (.fork (.fork (.fork
      (.leaf 0x4c6801c02004000000000000) (.leaf 0x580d008010000000000))
      (.leaf 0xa41a02404008010000000000)) (.fork (.leaf 0x380b06006004000000000000)
      (.leaf 0x1906806004000000000000))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0xe03801801000000000000000) (.leaf 0x7003805008010000000000))
      (.leaf 0x68140280500c000000000000)) (.fork (.fork (.leaf 0x2881303003004000000000000)
      (.leaf 0xe034030000000000)) (.leaf 0x701a03805008010000000000))) (.fork (.fork (.fork
      (.leaf 0x341801402004000000000000) (.leaf 0x4c0e004000000000000))
      (.leaf 0x701c04c0b01c000000000000)) (.fork (.leaf 0x381c02806004000000000000)
      (.leaf 0xe07003004000000000000)))) (.fork (.fork (.fork (.fork
      (.leaf 0x20c7003003000000000000000) (.leaf 0x430580c00c010000000000))
      (.leaf 0x1602c0600500c000000000000)) (.fork (.leaf 0x2c1901806004000000000000)
      (.leaf 0xd01a01c0c00c010000000000))) (.fork (.fork (.fork (.leaf 0x20c1503002004000000000000)
      (.leaf 0x380e018010000000000)) (.leaf 0x2141602805008010000000000)) (.fork
      (.leaf 0x1602606406004000000000000) (.leaf 0x1c0680500c000000000000))))))

/-- A part of `graphs10`. -/
def graphs10_11 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x1c00d00801000000000000000)
      (.leaf 0x1c0701c00c000000000000)) (.leaf 0x34130380e004000000000000)) (.fork (.fork
      (.leaf 0xe00c01803004000000000000) (.leaf 0x3407030030000000000))
      (.leaf 0x1a02c02c05008010000000000))) (.fork (.fork (.fork (.leaf 0x480901002004000000000000)
      (.leaf 0x290340a018010000000000)) (.leaf 0x1c1c04c0c00c000000000000)) (.fork
      (.leaf 0x3041102806004000000000000) (.leaf 0xc42a07007010020040000000)))) (.fork (.fork
      (.fork (.fork (.leaf 0x4881801403000000000000000) (.leaf 0x160580d008010000000000))
      (.leaf 0x3801c0280500c000000000000)) (.fork (.fork (.leaf 0x2481c03003004000000000000)
      (.leaf 0x10020040000000)) (.leaf 0x1c3801c0c008010000000000))) (.fork (.fork (.fork
      (.leaf 0x341c01402004000000000000) (.leaf 0xe007008010000000000))
      (.leaf 0x181802404008010000000000)) (.fork (.leaf 0x1240706006004000000000000)
      (.leaf 0xc106006004000000000000))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0xb01a01801000000000000000) (.leaf 0xb03805008010000000000))
      (.leaf 0x580c0280500c000000000000)) (.fork (.fork (.leaf 0x4c2c01803004000000000000)
      (.leaf 0xe038010000000000)) (.leaf 0x20c1a03005008010000000000))) (.fork (.fork (.fork
      (.leaf 0x4c0e01402004000000000000) (.leaf 0xe007000000000000000))
      (.leaf 0xb01c04c0d00c000000000000)) (.fork (.leaf 0x2441502806004000000000000)
      (.leaf 0x1303003004000000000000)))) (.fork (.fork (.fork (.fork
      (.leaf 0xd03103003000000000000000) (.leaf 0x430380c00c010000000000))
      (.leaf 0x20c1a0600500c000000000000)) (.fork (.leaf 0x241801806004000000000000)
      (.leaf 0x2c1c0300600c010000000000))) (.fork (.fork (.fork (.leaf 0x2441403002004000000000000)
      (.leaf 0x380a018010000000000)) (.leaf 0x1280d02805008010000000000)) (.fork
      (.leaf 0x580e06406004000000000000) (.leaf 0x380600500c000000000000)))))) (.fork (.fork (.fork
      (.fork (.fork (.fork (.leaf 0x2c00b01801000000000000000) (.leaf 0x702805008010000000000))
      (.leaf 0x244140300300c000000000000)) (.fork (.fork (.leaf 0x40c1801803004000000000000)
      (.leaf 0x1c1c01c020040000000)) (.leaf 0x20c1603005008010000000000))) (.fork (.fork (.fork
      (.leaf 0x381901002004000000000000) (.leaf 0xd06807038010000000000))
      (.leaf 0x581a0540c00c000000000000)) (.fork (.leaf 0x7001402806004000000000000)
      (.leaf 0x1801002004000000000000)))) (.fork (.fork (.fork (.fork
      (.leaf 0x3801303003000000000000000) (.leaf 0x70700600c010000000000))
      (.leaf 0x1c00e0600500c000000000000)) (.fork (.fork (.leaf 0x340e07003004000000000000)
      (.leaf 0x700c0000000)) (.leaf 0x583410c0c008010000000000))) (.fork (.fork (.fork
      (.leaf 0xb01303002004000000000000) (.leaf 0x340c00c010000000000))
      (.leaf 0x941c02c04008010000000000)) (.fork (.leaf 0x1c0e06006004000000000000)
      (.leaf 0x1c0300300c000000000000))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x343203801000000000000000) (.leaf 0x701c0c008010000000000))
      (.leaf 0x290140280500c000000000000)) (.fork (.fork (.leaf 0x1a01603003004000000000000)
      (.leaf 0x1c01c020040000000)) (.leaf 0x703803805008010000000000))) (.fork (.fork (.fork
      (.leaf 0xb01801402004000000000000) (.leaf 0x1c00c00c000000000000))
      (.leaf 0x2900702404008010000000000)) (.fork (.leaf 0x2445102806004000000000000)
      (.leaf 0x5102806004000000000000)))) (.fork (.fork (.fork (.fork
      (.leaf 0x1302307003000000000000000) (.leaf 0xc0301200c010000000000))
      (.leaf 0x1c860600500c000000000000)) (.fork (.leaf 0x1c00d02806004000000000000)
      (.leaf 0x340c0301200c010000000000))) (.fork (.fork (.fork (.leaf 0x20c1c03002004000000000000)
      (.leaf 0x2c06014030000000000)) (.leaf 0x701c02805008010000000000)) (.fork
      (.leaf 0x1c0d06806004000000000000) (.leaf 0x2c04c0c00c000000000000))))))

/-- A part of `graphs10`. -/
def graphs10_12 : Bank ℕ :=
  .fork graphs10_10 graphs10_11

/-- A part of `graphs10`. -/
def graphs10_13 : Bank ℕ :=
  .fork graphs10_9 graphs10_12

/-- A part of `graphs10`. -/
def graphs10_14 : Bank ℕ :=
  .fork graphs10_6 graphs10_13

/-- A part of `graphs10`. -/
def graphs10_15 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x1c00c00c00000000000000000)
      (.leaf 0x7004c0c00c000000000000)) (.leaf 0x580d06806004000000000000)) (.fork (.fork
      (.leaf 0x1c1603402004000000000000) (.leaf 0x300a014030000000000))
      (.leaf 0xb01c02805008010000000000))) (.fork (.fork (.fork (.leaf 0x1602507003000000000000000)
      (.leaf 0xb02406018010000000000)) (.leaf 0xb00e0680500c000000000000)) (.fork
      (.leaf 0x301102806004000000000000) (.leaf 0xa41a02406018010000000000)))) (.fork (.fork (.fork
      (.fork (.leaf 0xd00c00c03000000000000000) (.leaf 0x4301c0c008010000000000))
      (.leaf 0x380140280500c000000000000)) (.fork (.fork (.leaf 0x2441603003004000000000000)
      (.leaf 0xe018030040000000)) (.leaf 0x1c0a05005008010000000000))) (.fork (.fork (.fork
      (.leaf 0x4181801402004000000000000) (.leaf 0x1c1c00c000000000000))
      (.leaf 0x2c0e02404008010000000000)) (.fork (.leaf 0x2c5802806004000000000000)
      (.leaf 0x3402c06004000000000000))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x8c1801801000000000000000) (.leaf 0x1602805008010000000000))
      (.leaf 0x341c0300300c000000000000)) (.fork (.fork (.leaf 0x4881801803004000000000000)
      (.leaf 0x700e018030040000000)) (.leaf 0x2c1803005008010000000000))) (.fork (.fork (.fork
      (.leaf 0xa81901002004000000000000) (.leaf 0x1c0340c00c030000000000))
      (.leaf 0x1c01a0540c00c000000000000)) (.fork (.leaf 0x341502806004000000000000)
      (.leaf 0x1c01402004000000000000)))) (.fork (.fork (.fork (.fork
      (.leaf 0x1c01503003000000000000000) (.leaf 0x160700600c010000000000))
      (.leaf 0x2900e0600500c000000000000)) (.fork (.fork (.leaf 0x701c07003004000000000000)
      (.leaf 0x600c0100000)) (.leaf 0xb03801c0d008010000000000))) (.fork (.fork (.fork
      (.leaf 0x20c1303002004000000000000) (.leaf 0x580c00c010000000000))
      (.leaf 0x583402c04008010000000000)) (.fork (.leaf 0x680e06006004000000000000)
      (.leaf 0x1c0700300c000000000000)))))) (.fork (.fork (.fork (.fork (.fork (.fork
      (.leaf 0xb01c00801000000000000000) (.leaf 0x702004008010000000000))
      (.leaf 0x340b0580e004000000000000)) (.fork (.fork (.leaf 0x4440c01803004000000000000)
      (.leaf 0x8c1c030030000000000)) (.leaf 0x2480b03005008010000000000))) (.fork (.fork (.fork
      (.leaf 0x640901002004000000000000) (.leaf 0x700340a018010000000000))
      (.leaf 0xb01c04c0c00c000000000000)) (.fork (.leaf 0x241402806004000000000000)
      (.leaf 0x3203801000000000000000)))) (.fork (.fork (.fork (.fork
      (.leaf 0xb01a01403000000000000000) (.leaf 0xb0300600c010000000000))
      (.leaf 0x38580280500c000000000000)) (.fork (.fork (.leaf 0x1c3203003004000000000000)
      (.leaf 0x1c030040000000)) (.leaf 0x583801c0c008010000000000))) (.fork (.fork (.fork
      (.leaf 0xe01c01402004000000000000) (.leaf 0x1c0c008010000000000))
      (.leaf 0x2c1a02404008010000000000)) (.fork (.leaf 0x20c0706006004000000000000)
      (.leaf 0x2a06406004000000000000))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x1c3801801000000000000000) (.leaf 0x2903805008010000000000))
      (.leaf 0x2c140280500c000000000000)) (.fork (.fork (.leaf 0x2480d03003004000000000000)
      (.leaf 0x38014030000000000)) (.leaf 0x1481c03005008010000000000))) (.fork (.fork (.fork
      (.leaf 0x2480e01402004000000000000) (.leaf 0x6006004000000000000))
      (.leaf 0x2c160341c00c000000000000)) (.fork (.leaf 0x3041502806004000000000000)
      (.leaf 0x3203003004000000000000)))) (.fork (.fork (.fork (.fork
      (.leaf 0x1c03103003000000000000000) (.leaf 0x70580c00c010000000000))
      (.leaf 0x2901a0600500c000000000000)) (.fork (.leaf 0x641801806004000000000000)
      (.leaf 0x1241c0300600c010000000000))) (.fork (.fork (.fork (.leaf 0x341503002004000000000000)
      (.leaf 0x1c0b018010000000000)) (.leaf 0x2900d02805008010000000000)) (.fork
      (.leaf 0x1440e06406004000000000000) (.leaf 0x860600500c000000000000))))))

/-- A part of `graphs10`. -/
def graphs10_16 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0xc00c00801000000000000000)
      (.leaf 0x380580d00c000000000000)) (.leaf 0x381c06806004000000000000)) (.fork (.fork
      (.leaf 0x701c07002004000000000000) (.leaf 0xe00e014030000000000))
      (.leaf 0x1481c02c05008010000000000))) (.fork (.fork (.fork (.leaf 0x2c0b0e007000000000000000)
      (.leaf 0x70340a018010000000000)) (.leaf 0x541a0b00500c000000000000)) (.fork
      (.leaf 0xd01102806004000000000000) (.leaf 0x1841c0340a018010000000000)))) (.fork (.fork
      (.fork (.fork (.leaf 0xe01801403000000000000000) (.leaf 0x1c0340c008010000000000))
      (.leaf 0x1281c0280500c000000000000)) (.fork (.fork (.leaf 0x4c1c03003004000000000000)
      (.leaf 0x38010000000000)) (.leaf 0x341a01c0c008010000000000))) (.fork (.fork (.fork
      (.leaf 0x1301a01402004000000000000) (.leaf 0x2c05008010000000000))
      (.leaf 0x2180e02404008010000000000)) (.fork (.leaf 0x1603402c06004000000000000)
      (.leaf 0x706006004000000000000))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x1a01901801000000000000000) (.leaf 0x1803005008010000000000))
      (.leaf 0x2c180180500c000000000000)) (.fork (.fork (.leaf 0x1901c01803004000000000000)
      (.leaf 0xb018010000000000)) (.leaf 0x701a03005008010000000000))) (.fork (.fork (.fork
      (.leaf 0x540c01402004000000000000) (.leaf 0x2a07007010020040000000))
      (.leaf 0x54190d00c00c000000000000)) (.fork (.leaf 0x1441502806004000000000000)
      (.leaf 0x3403402004000000000000)))) (.fork (.fork (.fork (.fork
      (.leaf 0x7003003003000000000000000) (.leaf 0xd0380c00c010000000000))
      (.leaf 0x701a0600500c000000000000)) (.fork (.leaf 0x4c0901806004000000000000)
      (.leaf 0xb01a0300600c010000000000))) (.fork (.fork (.fork (.leaf 0x341403002004000000000000)
      (.leaf 0xe007018010000000000)) (.leaf 0x583802c04008010000000000)) (.fork
      (.leaf 0x20c5806006004000000000000) (.leaf 0x60600500c000000000000)))))) (.fork (.fork (.fork
      (.fork (.fork (.fork (.leaf 0xb01c00c01000000000000000) (.leaf 0x702c04008010000000000))
      (.leaf 0x34140300300c000000000000)) (.fork (.fork (.leaf 0x901801803004000000000000)
      (.leaf 0x1c0c014020040000000)) (.leaf 0x3080e03005008010000000000))) (.fork (.fork (.fork
      (.leaf 0x241801002004000000000000) (.leaf 0xd0700b018010000000000))
      (.leaf 0x4c160540c00c000000000000)) (.fork (.leaf 0x2441402806004000000000000)
      (.leaf 0x2507003000000000000000)))) (.fork (.fork (.fork (.fork
      (.leaf 0x1c00703003000000000000000) (.leaf 0x490300600c010000000000))
      (.leaf 0x580e0600500c000000000000)) (.fork (.fork (.leaf 0x1909203003004000000000000)
      (.leaf 0x1c0500c0000000)) (.leaf 0x10c0e0340c008010000000000))) (.fork (.fork (.fork
      (.leaf 0x700c03002004000000000000) (.leaf 0x340600c010000000000))
      (.leaf 0x941602c04008010000000000)) (.fork (.leaf 0x1240b06006004000000000000)
      (.leaf 0x5806806004000000000000))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0xc40e03801000000000000000) (.leaf 0x707005008010000000000))
      (.leaf 0xe0140280500c000000000000)) (.fork (.fork (.leaf 0x341603003004000000000000)
      (.leaf 0x7010020040000000)) (.leaf 0x1483403805008010000000000))) (.fork (.fork (.fork
      (.leaf 0x641801402004000000000000) (.leaf 0x680500c000000000000))
      (.leaf 0x2c0702004008010000000000)) (.fork (.leaf 0x1441c02806004000000000000)
      (.leaf 0x1c08803004000000000000)))) (.fork (.fork (.fork (.fork
      (.leaf 0x1503203403000000000000000) (.leaf 0x340580e00c010000000000))
      (.leaf 0x34380600500c000000000000)) (.fork (.leaf 0xe01901806004000000000000)
      (.leaf 0x38520340c00c010000000000))) (.fork (.fork (.fork (.leaf 0x2881503002004000000000000)
      (.leaf 0x380e038010000000000)) (.leaf 0x1c1c02805008010000000000)) (.fork
      (.leaf 0x1442a06406004000000000000) (.leaf 0x3801c0c00c000000000000))))))

/-- A part of `graphs10`. -/
def graphs10_17 : Bank ℕ :=
  .fork graphs10_15 graphs10_16

/-- A part of `graphs10`. -/
def graphs10_18 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x10c3801c00000000000000000)
      (.leaf 0x380540c00c000000000000)) (.leaf 0x1c00d06806004000000000000)) (.fork (.fork
      (.leaf 0x1c0707002004000000000000) (.leaf 0xe00a014030000000000))
      (.leaf 0x2841c02805008010000000000))) (.fork (.fork (.fork
      (.leaf 0x1c02c07003000000000000000) (.leaf 0x4501c0a018010000000000))
      (.leaf 0xb01c0680500c000000000000)) (.fork (.leaf 0x541102806004000000000000)
      (.leaf 0xa41c01c0a018010000000000)))) (.fork (.fork (.fork (.fork
      (.leaf 0xe00601403000000000000000) (.leaf 0x70300c008010000000000))
      (.leaf 0x341c0280500c000000000000)) (.fork (.fork (.leaf 0x3801603003004000000000000)
      (.leaf 0x701c060040000000)) (.leaf 0xa40a05005008010000000000))) (.fork (.fork (.fork
      (.leaf 0x341a01402004000000000000) (.leaf 0x2004008010000000000))
      (.leaf 0xa40e02404008010000000000)) (.fork (.leaf 0x381502c06004000000000000)
      (.leaf 0x1603806004000000000000))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x2a01801801000000000000000) (.leaf 0xb03005008010000000000))
      (.leaf 0x2441c0300300c000000000000)) (.fork (.fork (.leaf 0x2c1c01803004000000000000)
      (.leaf 0xc008010000000000)) (.leaf 0x341a03005008010000000000))) (.fork (.fork (.fork
      (.leaf 0x700a01402004000000000000) (.leaf 0x2a0340a014030000000000))
      (.leaf 0x4c130d00c00c000000000000)) (.fork (.leaf 0x981502806004000000000000)
      (.leaf 0x1c03002004000000000000)))) (.fork (.fork (.fork (.fork
      (.leaf 0x543003003000000000000000) (.leaf 0x2c0340c00c010000000000))
      (.leaf 0x341a0600500c000000000000)) (.fork (.fork (.leaf 0x700c08803004000000000000)
      (.leaf 0x1c0000000000000000000000)) (.leaf 0x1c180300600c010000000000))) (.fork (.fork (.fork
      (.leaf 0xc1403002004000000000000) (.leaf 0x700e00c010000000000))
      (.leaf 0x1483402c04008010000000000)) (.fork (.leaf 0x2180e06006004000000000000)
      (.leaf 0x580280500c000000000000)))))) (.fork (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x4c00c00c01000000000000000) (.leaf 0xb02404008010000000000))
      (.leaf 0x540c0300300c000000000000)) (.fork (.fork (.leaf 0x381801803004000000000000)
      (.leaf 0x380d02c070000000000)) (.leaf 0xa40e03005008010000000000))) (.fork (.fork (.fork
      (.leaf 0xd00b01002004000000000000) (.leaf 0xe0340b018010000000000))
      (.leaf 0xb00b0540c00c000000000000)) (.fork (.leaf 0x641402806004000000000000)
      (.leaf 0x7003003000000000000000)))) (.fork (.fork (.fork (.fork
      (.leaf 0x683801403000000000000000) (.leaf 0x180300600c010000000000))
      (.leaf 0x1c0e0600500c000000000000)) (.fork (.fork (.leaf 0x2443203003004000000000000)
      (.leaf 0x1c060040000000)) (.leaf 0x68070300c008010000000000))) (.fork (.fork (.fork
      (.leaf 0x682401402004000000000000) (.leaf 0x380d008010000000000))
      (.leaf 0x941a02404008010000000000)) (.fork (.leaf 0x2c0b06006004000000000000)
      (.leaf 0xd06806004000000000000))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x683801801000000000000000) (.leaf 0x5803805008010000000000))
      (.leaf 0x64140280500c000000000000)) (.fork (.fork (.leaf 0x3400e03003004000000000000)
      (.leaf 0x1c030030000000000)) (.leaf 0x1601c03405008010000000000))) (.fork (.fork (.fork
      (.leaf 0x2c1801402004000000000000) (.leaf 0xe007004000000000000))
      (.leaf 0xe0070701c00c000000000000)) (.fork (.leaf 0x341c02806004000000000000)
      (.leaf 0x707003004000000000000)))) (.fork (.fork (.fork (.fork
      (.leaf 0x2845403003000000000000000) (.leaf 0x160580c00c010000000000))
      (.leaf 0x1482c0600500c000000000000)) (.fork (.leaf 0x1c1901806004000000000000)
      (.leaf 0xb01a01c0c00c010000000000))) (.fork (.fork (.fork (.leaf 0xe01503002004000000000000)
      (.leaf 0x1c0e018010000000000)) (.leaf 0xa41602805008010000000000)) (.fork
      (.leaf 0x1242606406004000000000000) (.leaf 0xb0680500c000000000000))))))

/-- A part of `graphs10`. -/
def graphs10_19 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0xc80d00801000000000000000)
      (.leaf 0xd0341c00c000000000000)) (.leaf 0x982606407004000000000000)) (.fork (.fork
      (.leaf 0x640c01803004000000000000) (.leaf 0x2c07030030000000000))
      (.leaf 0xd02c02c05008010000000000))) (.fork (.fork (.fork (.leaf 0x4c0801002004000000000000)
      (.leaf 0x1c0340a018010000000000)) (.leaf 0x1480d04c0c00c000000000000)) (.fork
      (.leaf 0x1c01102806004000000000000) (.leaf 0xe03103807010020040000000)))) (.fork (.fork
      (.fork (.fork (.leaf 0x4841801403000000000000000) (.leaf 0x70580d008010000000000))
      (.leaf 0x3401c0280500c000000000000)) (.fork (.fork (.leaf 0x2441c03003004000000000000)
      (.leaf 0x2c070000000000)) (.leaf 0x1483401c0c008010000000000))) (.fork (.fork (.fork
      (.leaf 0x2c1c01402004000000000000) (.leaf 0x2c07008010000000000))
      (.leaf 0x3800e02404008010000000000)) (.fork (.leaf 0xe00706006004000000000000)
      (.leaf 0x5806006004000000000000))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0xa41a01801000000000000000) (.leaf 0x703805008010000000000))
      (.leaf 0x4c0c0280500c000000000000)) (.fork (.fork (.leaf 0x3801c01803004000000000000)
      (.leaf 0x7038010000000000)) (.leaf 0xd01a03005008010000000000))) (.fork (.fork (.fork
      (.leaf 0x4440c01402004000000000000) (.leaf 0x3807007014020040000000))
      (.leaf 0x381c04c0d00c000000000000)) (.fork (.leaf 0x2141502806004000000000000)
      (.leaf 0x1c01803004000000000000)))) (.fork (.fork (.fork (.fork
      (.leaf 0xc83103003000000000000000) (.leaf 0x340380c00c010000000000))
      (.leaf 0x1a01a0600500c000000000000)) (.fork (.leaf 0x1c1801806004000000000000)
      (.leaf 0x1601a0300600c010000000000))) (.fork (.fork (.fork
      (.leaf 0x20c1403002004000000000000) (.leaf 0x340a018010000000000))
      (.leaf 0x380d02805008010000000000)) (.fork (.leaf 0x380e06406004000000000000)
      (.leaf 0x2c0600500c000000000000)))))) (.fork (.fork (.fork (.fork (.fork (.fork
      (.leaf 0xd00a01801000000000000000) (.leaf 0x4a01c05008010000000000))
      (.leaf 0x20c140300300c000000000000)) (.fork (.fork (.leaf 0x2241801803004000000000000)
      (.leaf 0x700e014020040000000)) (.leaf 0x1601603005008010000000000))) (.fork (.fork (.fork
      (.leaf 0x40c1801002004000000000000) (.leaf 0x1a06829018010000000000))
      (.leaf 0x541a0540c00c000000000000)) (.fork (.leaf 0x6041402806004000000000000)
      (.leaf 0xb0e007000000000000000)))) (.fork (.fork (.fork (.fork
      (.leaf 0x1901303003000000000000000) (.leaf 0xd0500600c010000000000))
      (.leaf 0x1a00e0600500c000000000000)) (.fork (.fork (.leaf 0x1c0e07003004000000000000)
      (.leaf 0x70040000000)) (.leaf 0x341c10c0c008010000000000))) (.fork (.fork (.fork
      (.leaf 0x1c1303002004000000000000) (.leaf 0x300c00c010000000000))
      (.leaf 0x381c02c04008010000000000)) (.fork (.leaf 0x3800b06006004000000000000)
      (.leaf 0x130300300c000000000000))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x1c03103801000000000000000) (.leaf 0xb0e007008010000000000))
      (.leaf 0x250140280500c000000000000)) (.fork (.fork (.leaf 0x1901603003004000000000000)
      (.leaf 0xe014020040000000)) (.leaf 0x683803805008010000000000))) (.fork (.fork (.fork
      (.leaf 0x981801402004000000000000) (.leaf 0xd00c00c000000000000))
      (.leaf 0x2180702404008010000000000)) (.fork (.leaf 0x2145102806004000000000000)
      (.leaf 0x1c02806004000000000000)))) (.fork (.fork (.fork (.fork
      (.leaf 0x8c2307003000000000000000) (.leaf 0x70301200c010000000000))
      (.leaf 0x308380600500c000000000000)) (.fork (.leaf 0x1440d02806004000000000000)
      (.leaf 0x1c0c0301200c010000000000))) (.fork (.fork (.fork (.leaf 0x701c03002004000000000000)
      (.leaf 0x10c0c00c030000000000)) (.leaf 0x581c02805008010000000000)) (.fork
      (.leaf 0x1240b06806004000000000000) (.leaf 0x1c04c0c00c000000000000))))))

/-- A part of `graphs10`. -/
def graphs10_20 : Bank ℕ :=
  .fork graphs10_18 graphs10_19

/-- A part of `graphs10`. -/
def graphs10_21 : Bank ℕ :=
  .fork graphs10_17 graphs10_20

/-- A part of `graphs10`. -/
def graphs10_22 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x1901c00c00000000000000000)
      (.leaf 0x1a0540c00c000000000000)) (.leaf 0x1240d06806004000000000000)) (.fork (.fork
      (.leaf 0x1a01603402004000000000000) (.leaf 0x700a014030000000000))
      (.leaf 0x2141c02805008010000000000))) (.fork (.fork (.fork (.leaf 0x4c2c07003000000000000000)
      (.leaf 0x1a02406018010000000000)) (.leaf 0x2c1c0680500c000000000000)) (.fork
      (.leaf 0x381102806004000000000000) (.leaf 0x1841a02406018010000000000)))) (.fork (.fork
      (.fork (.fork (.leaf 0x8c1c00c03000000000000000) (.leaf 0x7001c0c008010000000000))
      (.leaf 0x680140280500c000000000000)) (.fork (.fork (.leaf 0x2c01603003004000000000000)
      (.leaf 0x7038030040000000)) (.leaf 0x340a05005008010000000000))) (.fork (.fork (.fork
      (.leaf 0x1c1a01402004000000000000) (.leaf 0x701c00c000000000000))
      (.leaf 0x580e02404008010000000000)) (.fork (.leaf 0x2145802806004000000000000)
      (.leaf 0x5802c06004000000000000))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0xa81801801000000000000000) (.leaf 0x703005008010000000000))
      (.leaf 0x701c0300300c000000000000)) (.fork (.fork (.leaf 0x6041801803004000000000000)
      (.leaf 0x1c00c000000000000)) (.leaf 0x1c1a03005008010000000000))) (.fork (.fork (.fork
      (.leaf 0x4c0a01402004000000000000) (.leaf 0x1c0300a014030000000000))
      (.leaf 0x10c130b00c00c000000000000)) (.fork (.leaf 0x4c1502806004000000000000)
      (.leaf 0x1303002004000000000000)))) (.fork (.fork (.fork (.fork
      (.leaf 0xc3003003000000000000000) (.leaf 0x2c01c0c00c010000000000))
      (.leaf 0x1c1a0600500c000000000000)) (.fork (.fork (.leaf 0x982607003004000000000000)
      (.leaf 0x40000000000000000000000)) (.leaf 0x68340380d008010000000000))) (.fork (.fork (.fork
      (.leaf 0x2c01303002004000000000000) (.leaf 0x1480c00c010000000000))
      (.leaf 0xd03402c04008010000000000)) (.fork (.leaf 0x1440e06006004000000000000)
      (.leaf 0x1c0280500c000000000000)))))) (.fork (.fork (.fork (.fork (.fork (.fork
      (.leaf 0xc80c00c01000000000000000) (.leaf 0x702404008010000000000))
      (.leaf 0x701a0580e004000000000000)) (.fork (.fork (.leaf 0x2c1801803004000000000000)
      (.leaf 0x340e034030000000000)) (.leaf 0x3080b03005008010000000000))) (.fork (.fork (.fork
      (.leaf 0xe00901002004000000000000) (.leaf 0x450a40a018010000000000))
      (.leaf 0x1c01c04c0c00c000000000000)) (.fork (.leaf 0x381402806004000000000000)
      (.leaf 0x3003003000000000000000)))) (.fork (.fork (.fork (.fork
      (.leaf 0x1c3801403000000000000000) (.leaf 0xe0300600c010000000000))
      (.leaf 0xb0070600500c000000000000)) (.fork (.fork (.leaf 0x4c3203003004000000000000)
      (.leaf 0xc060040000000)) (.leaf 0x1483801c0c008010000000000))) (.fork (.fork (.fork
      (.leaf 0x2881c01402004000000000000) (.leaf 0x340c008010000000000))
      (.leaf 0x381a02404008010000000000)) (.fork (.leaf 0x3040706006004000000000000)
      (.leaf 0x4906406004000000000000))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x383801801000000000000000) (.leaf 0x4a03805008010000000000))
      (.leaf 0x38140280500c000000000000)) (.fork (.fork (.leaf 0x2440e03003004000000000000)
      (.leaf 0x3030030000000000)) (.leaf 0x1481603405008010000000000))) (.fork (.fork (.fork
      (.leaf 0x1c1801402004000000000000) (.leaf 0x6806004000000000000))
      (.leaf 0x2c070701c00c000000000000)) (.fork (.leaf 0x3801502806004000000000000)
      (.leaf 0x9203003004000000000000)))) (.fork (.fork (.fork (.fork
      (.leaf 0x2483103003000000000000000) (.leaf 0xd0580c00c010000000000))
      (.leaf 0x3801a0600500c000000000000)) (.fork (.leaf 0x40c1801806004000000000000)
      (.leaf 0x1c01c0300600c010000000000))) (.fork (.fork (.fork (.leaf 0xa81503002004000000000000)
      (.leaf 0xa40b018010000000000)) (.leaf 0x3800d02805008010000000000)) (.fork
      (.leaf 0x1c2606406004000000000000) (.leaf 0xe00600500c000000000000))))))

/-- A part of `graphs10`. -/
def graphs10_23 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0xd00c00801000000000000000)
      (.leaf 0xb01c1c00c000000000000)) (.leaf 0x1c1612406004000000000000)) (.fork (.fork
      (.leaf 0x540c01803004000000000000) (.leaf 0xa81c014030000000000))
      (.leaf 0x382c02c05008010000000000))) (.fork (.fork (.fork (.leaf 0x400801002004000000000000)
      (.leaf 0xe0340a018010000000000)) (.leaf 0x380d04c0c00c000000000000)) (.fork
      (.leaf 0x1441102806004000000000000) (.leaf 0x1c540a40a018010000000000)))) (.fork (.fork
      (.fork (.fork (.leaf 0x1a01801403000000000000000) (.leaf 0x520340c008010000000000))
      (.leaf 0x1a01c0280500c000000000000)) (.fork (.fork (.leaf 0xc81c03003004000000000000)
      (.leaf 0x34030000000000)) (.leaf 0x683401c0c008010000000000))) (.fork (.fork (.fork
      (.leaf 0x1901a01402004000000000000) (.leaf 0x3805008010000000000))
      (.leaf 0x2900e02404008010000000000)) (.fork (.leaf 0x1c0706006004000000000000)
      (.leaf 0xe06006004000000000000))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x3801901801000000000000000) (.leaf 0x1c03005008010000000000))
      (.leaf 0x40c180180500c000000000000)) (.fork (.fork (.leaf 0x2a01c01803004000000000000)
      (.leaf 0x29018010000000000)) (.leaf 0xa41a03005008010000000000))) (.fork (.fork (.fork
      (.leaf 0x680c01402004000000000000) (.leaf 0xe0e007010020040000000))
      (.leaf 0x70190d00c00c000000000000)) (.fork (.leaf 0x1a01502806004000000000000)
      (.leaf 0xd07002004000000000000)))) (.fork (.fork (.fork (.fork
      (.leaf 0x583103003000000000000000) (.leaf 0x1c0380c00c010000000000))
      (.leaf 0x1281a0600500c000000000000)) (.fork (.leaf 0x640901806004000000000000)
      (.leaf 0xe01a0300600c010000000000))) (.fork (.fork (.fork (.leaf 0x641403002004000000000000)
      (.leaf 0x1c0a018010000000000)) (.leaf 0xd03801c05008010000000000)) (.fork
      (.leaf 0x1c0e06406004000000000000) (.leaf 0xe0600500c000000000000)))))) (.fork (.fork (.fork
      (.fork (.fork (.fork (.leaf 0xe00601801000000000000000) (.leaf 0x3402c04008010000000000))
      (.leaf 0x64140300300c000000000000)) (.fork (.fork (.leaf 0xa81801803004000000000000)
      (.leaf 0x380e014020040000000)) (.leaf 0xa41603005008010000000000))) (.fork (.fork (.fork
      (.leaf 0x601801002004000000000000) (.leaf 0x290700b018010000000000))
      (.leaf 0x1c1a0540c00c000000000000)) (.fork (.leaf 0x3041402806004000000000000)
      (.leaf 0x2a06407000000000000000)))) (.fork (.fork (.fork (.fork
      (.leaf 0x8c1303003000000000000000) (.leaf 0x160340600c010000000000))
      (.leaf 0xb00e0600500c000000000000)) (.fork (.fork (.leaf 0x1c3403803004000000000000)
      (.leaf 0x1c0701c0000000)) (.leaf 0xe0160340c008010000000000))) (.fork (.fork (.fork
      (.leaf 0x2480d03002004000000000000) (.leaf 0x1240600c010000000000))
      (.leaf 0x2c1c02c04008010000000000)) (.fork (.leaf 0x1c00b06006004000000000000)
      (.leaf 0x3404c0e004000000000000))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x1c01303801000000000000000) (.leaf 0xd07005008010000000000))
      (.leaf 0x214140280500c000000000000)) (.fork (.fork (.leaf 0xe01603003004000000000000)
      (.leaf 0x7014020040000000)) (.leaf 0x1c3803805008010000000000))) (.fork (.fork (.fork
      (.leaf 0x701801402004000000000000) (.leaf 0x4c0c00c000000000000))
      (.leaf 0xe00702004008010000000000)) (.fork (.leaf 0x3401c02806004000000000000)
      (.leaf 0x5801c06004000000000000)))) (.fork (.fork (.fork (.fork
      (.leaf 0x1c00d07003000000000000000) (.leaf 0xd0700e00c010000000000))
      (.leaf 0x214380600500c000000000000)) (.fork (.leaf 0x1600c02806004000000000000)
      (.leaf 0xe00e0580c00c010000000000))) (.fork (.fork (.fork (.leaf 0x341c03002004000000000000)
      (.leaf 0x300c00c030000000000)) (.leaf 0x341c02805008010000000000)) (.fork
      (.leaf 0x1c02a06406004000000000000) (.leaf 0x704c0c00c000000000000))))))

/-- A part of `graphs10`. -/
def graphs10_24 : Bank ℕ :=
  .fork graphs10_22 graphs10_23

/-- A part of `graphs10`. -/
def graphs10_25 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0xe00400801000000000000000)
      (.leaf 0x430d00c00c000000000000)) (.leaf 0x1601906806004000000000000)) (.fork (.fork
      (.leaf 0x340d07002004000000000000) (.leaf 0x1c0e014030000000000))
      (.leaf 0x381c02c05008010000000000))) (.fork (.fork (.fork (.leaf 0x1c070e007000000000000000)
      (.leaf 0xe0300a018010000000000)) (.leaf 0x1a01c0680500c000000000000)) (.fork
      (.leaf 0x701102806004000000000000) (.leaf 0x1841c01c0a018010000000000)))) (.fork (.fork
      (.fork (.fork (.leaf 0x981801403000000000000000) (.leaf 0xd0340c008010000000000))
      (.leaf 0x541c0280500c000000000000)) (.fork (.fork (.leaf 0x341c03003004000000000000)
      (.leaf 0x7038070040000000)) (.leaf 0xd02506807008010000000000))) (.fork (.fork (.fork
      (.leaf 0x1141a01402004000000000000) (.leaf 0x2c04008010000000000))
      (.leaf 0x1840e02404008010000000000)) (.fork (.leaf 0x1c3402c06004000000000000)
      (.leaf 0x306006004000000000000))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x981901801000000000000000) (.leaf 0xe03005008010000000000))
      (.leaf 0x701c0700300c000000000000)) (.fork (.fork (.leaf 0x981c01803004000000000000)
      (.leaf 0xe00c010000000000)) (.leaf 0x581a03005008010000000000))) (.fork (.fork (.fork
      (.leaf 0x2480b01402004000000000000) (.leaf 0x2a0700a014030000000000))
      (.leaf 0x144150d00c00c000000000000)) (.fork (.leaf 0xe01502806004000000000000)
      (.leaf 0x1603402004000000000000)))) (.fork (.fork (.fork (.fork
      (.leaf 0x1503003003000000000000000) (.leaf 0x700340c00c010000000000))
      (.leaf 0x641a0600500c000000000000)) (.fork (.fork (.leaf 0x1c1c08803004000000000000)
      (.leaf 0xc0100000000000000000000)) (.leaf 0x124180300600c010000000000))) (.fork (.fork (.fork
      (.leaf 0x241403002004000000000000) (.leaf 0x3806018010000000000))
      (.leaf 0x1c3802c04008010000000000)) (.fork (.leaf 0x20c4906006004000000000000)
      (.leaf 0xd00280500c000000000000)))))) (.fork (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x8c1c00c01000000000000000) (.leaf 0x1802404008010000000000))
      (.leaf 0x1c140300300c000000000000)) (.fork (.fork (.leaf 0x681801803004000000000000)
      (.leaf 0x3807010020040000000)) (.leaf 0x2480e03005008010000000000))) (.fork (.fork (.fork
      (.leaf 0xc1801002004000000000000) (.leaf 0x290680b018010000000000))
      (.leaf 0x38130540c00c000000000000)) (.fork (.leaf 0x1601402806004000000000000)
      (.leaf 0x7003403000000000000000)))) (.fork (.fork (.fork (.fork
      (.leaf 0x1303801403000000000000000) (.leaf 0x1c0300600c010000000000))
      (.leaf 0x380e0600500c000000000000)) (.fork (.fork (.leaf 0x1c9203003004000000000000)
      (.leaf 0x1c0300c0000000)) (.leaf 0x10c070300c008010000000000))) (.fork (.fork (.fork
      (.leaf 0x2c00703002004000000000000) (.leaf 0x700d008010000000000))
      (.leaf 0xe01a02404008010000000000)) (.fork (.leaf 0xa80b06006004000000000000)
      (.leaf 0x1c06806004000000000000))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x2243801801000000000000000) (.leaf 0xd05005008010000000000))
      (.leaf 0xb0140280500c000000000000)) (.fork (.fork (.leaf 0x1c1603003004000000000000)
      (.leaf 0x1c034030000000000)) (.leaf 0x941a03805008010000000000))) (.fork (.fork (.fork
      (.leaf 0x381801402004000000000000) (.leaf 0x580e004000000000000))
      (.leaf 0x701602c1901c000000000000)) (.fork (.leaf 0x581c02806004000000000000)
      (.leaf 0x1c07003004000000000000)))) (.fork (.fork (.fork (.fork
      (.leaf 0x2447003003000000000000000) (.leaf 0x520580c00c010000000000))
      (.leaf 0x2142c0600500c000000000000)) (.fork (.leaf 0x381901806004000000000000)
      (.leaf 0xe01a01c0c00c010000000000))) (.fork (.fork (.fork (.leaf 0x2441503002004000000000000)
      (.leaf 0xa40e018010000000000)) (.leaf 0x2501602805008010000000000)) (.fork
      (.leaf 0x1a02606406004000000000000) (.leaf 0x2c0680500c000000000000))))))

/-- A part of `graphs10`. -/
def graphs10_26 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x8c1c00801000000000000000)
      (.leaf 0x70381901c000000000000)) (.leaf 0x382c04c0e004000000000000)) (.fork (.fork
      (.leaf 0x1500c01803004000000000000) (.leaf 0x7007030030000000000))
      (.leaf 0x380b03005008010000000000))) (.fork (.fork (.fork (.leaf 0x4c0901002004000000000000)
      (.leaf 0x380340a018010000000000)) (.leaf 0x4c1c04c0c00c000000000000)) (.fork
      (.leaf 0x3401102806004000000000000) (.leaf 0x3801801000000000000000)))) (.fork (.fork (.fork
      (.fork (.leaf 0x5801801403000000000000000) (.leaf 0xd0700d008010000000000))
      (.leaf 0x3402c0280500c000000000000)) (.fork (.fork (.leaf 0x2881c03003004000000000000)
      (.leaf 0x14020040000000)) (.leaf 0x2c3801c0c008010000000000))) (.fork (.fork (.fork
      (.leaf 0x681c01402004000000000000) (.leaf 0xc0c008010000000000))
      (.leaf 0x2c1802404008010000000000)) (.fork (.leaf 0x1600706006004000000000000)
      (.leaf 0xe06406004000000000000))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x2841a01801000000000000000) (.leaf 0x1603805008010000000000))
      (.leaf 0xd00c0280500c000000000000)) (.fork (.fork (.leaf 0x2442c01803004000000000000)
      (.leaf 0xe014030000000000)) (.leaf 0x2841a03005008010000000000))) (.fork (.fork (.fork
      (.leaf 0x1440e01402004000000000000) (.leaf 0x7002004000000000000))
      (.leaf 0x583404c0d00c000000000000)) (.fork (.leaf 0x2901502806004000000000000)
      (.leaf 0x1603003004000000000000)))) (.fork (.fork (.fork (.fork
      (.leaf 0x1303103003000000000000000) (.leaf 0x520380c00c010000000000))
      (.leaf 0x2141a0600500c000000000000)) (.fork (.leaf 0x381801806004000000000000)
      (.leaf 0x681c0300600c010000000000))) (.fork (.fork (.fork (.leaf 0x6041403002004000000000000)
      (.leaf 0xa40a018010000000000)) (.leaf 0x1480d02805008010000000000)) (.fork
      (.leaf 0x980e06406004000000000000) (.leaf 0x680600500c000000000000)))))) (.fork (.fork (.fork
      (.fork (.fork (.fork (.leaf 0x2c00e01801000000000000000) (.leaf 0xd02805008010000000000))
      (.leaf 0x604140300300c000000000000)) (.fork (.fork (.leaf 0x4141801803004000000000000)
      (.leaf 0x381c01c020040000000)) (.leaf 0x2481603005008010000000000))) (.fork (.fork (.fork
      (.leaf 0x681901002004000000000000) (.leaf 0x70300c00c030000000000))
      (.leaf 0xb01a0540c00c000000000000)) (.fork (.leaf 0x1c1502806004000000000000)
      (.leaf 0x1901002004000000000000)))) (.fork (.fork (.fork (.fork
      (.leaf 0xa81503003000000000000000) (.leaf 0xb0700600c010000000000))
      (.leaf 0x20c0e0600500c000000000000)) (.fork (.fork (.leaf 0x380e07003004000000000000)
      (.leaf 0x701c0000000)) (.leaf 0xd03410c0c008010000000000))) (.fork (.fork (.fork
      (.leaf 0x1901303002004000000000000) (.leaf 0x380c00c010000000000))
      (.leaf 0xd01c02c04008010000000000)) (.fork (.leaf 0x380e06006004000000000000)
      (.leaf 0x910300300c000000000000))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x543203801000000000000000) (.leaf 0xb01c0c008010000000000))
      (.leaf 0x2c0140280500c000000000000)) (.fork (.fork (.leaf 0x1c01603003004000000000000)
      (.leaf 0x7018030040000000)) (.leaf 0x943803805008010000000000))) (.fork (.fork (.fork
      (.leaf 0x40c1801402004000000000000) (.leaf 0x580d00c000000000000))
      (.leaf 0x2180b02404008010000000000)) (.fork (.leaf 0x2905102806004000000000000)
      (.leaf 0x5802806004000000000000)))) (.fork (.fork (.fork (.fork
      (.leaf 0x682507003000000000000000) (.leaf 0x830301200c010000000000))
      (.leaf 0x1a0860600500c000000000000)) (.fork (.leaf 0x3400d02806004000000000000)
      (.leaf 0x341a02406018010000000000))) (.fork (.fork (.fork (.leaf 0x2441c03002004000000000000)
      (.leaf 0x7006014030000000000)) (.leaf 0x941c02805008010000000000)) (.fork
      (.leaf 0x2c0d06806004000000000000) (.leaf 0x3404c0c00c000000000000))))))

/-- A part of `graphs10`. -/
def graphs10_27 : Bank ℕ :=
  .fork graphs10_25 graphs10_26

/-- A part of `graphs10`. -/
def graphs10_28 : Bank ℕ :=
  .fork graphs10_24 graphs10_27

/-- A part of `graphs10`. -/
def graphs10_29 : Bank ℕ :=
  .fork graphs10_21 graphs10_28

/-- A part of `graphs10`. -/
def graphs10_30 : Bank ℕ :=
  .fork graphs10_14 graphs10_29

/-- The graphs on 10 vertices. -/
def graphs10 : Bank ℕ :=
  graphs10_30

end RACatalog.S4N0.RA2997
