/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Theory.Bounded2997

/-!
# The board 8_103 of $2997_{3013}$

The board of the chart 103 of the far graphs on 8 vertices, and the clauses of its refutation
(`Solution.Theory.Bounded`): clause `i` is `clauseOf 14 (db8_103.read i)`.
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S4N0.RA2997

open Cslib.RelationAlgebra Bounded

/-- The board 8_103. -/
def board8_103 : Board :=
  ⟨30,
    (words [0x842108410842101, 0x82208822088220a1, 0xad6110820a082208, 0x7bdef7bdeb5ad6b5,
        0x10448f7bdef7bdef, 0xef7ad6b5ad6b5884, 0xdef7bdef7bdef7bd, 0xad6b5ad620822223,
        0x7bdef7bdef7bdeb5, 0xb584111088f7bdef, 0xef7bdef7ad6b5ad6, 0x84123def7bdef7bd,
        0xbdeb5ad6b5ad6088, 0x7bdef7bdef7bdef7, 0x420c6306d6b5ad0f, 0x631bdef7bde420c8,
        0x26b5ad6b43de318c, 0xbde423de41908318, 0x5ad031bde318c6f7, 0xf7908320c131ad6b,
        0x631bde31bde423de, 0x6098c6b5ad6b40c, 0xbde423def7bde421, 0x22d6b5ad0318c631,
        0x318c6318c6304c84, 0x6b43def7bde423de, 0xc63182641908b5ad, 0xbde423de31bde318,
        0x1908322d6b5ad0f7, 0xf78c631bde318c13, 0x6b5ad6b43de423de, 0xc631bde098c64210,
        0xbc2423def7bde318, 0x7c631bdef23def7, 0xfffffffffffffff3, 0x6f7bc8f7bdef13ff,
        0xfffffffffc26f18c, 0xbdef7bc2ffffffff, 0xfcc1ffcde31bde47, 0xf13fffffffffffff,
        0xf378c6f791ef7bde, 0xffffffffffff09bf, 0xbc8f7bdef7bc2fff, 0xffff307ffffcc6f1,
        0xf7bdef13ffffffff, 0x6fffff31bc6f23de, 0xc2ffffffffffffc2, 0xcc63791ef7bdef7b,
        0xffffffcc1fffffff, 0x47bdef7bdef13fff, 0xf09bfffffff318de, 0xdef7bc2fffffffff,
        0xffffffdef23c631b, 0x13fffffff307ffff, 0xf7bc8f18c6f7bdef, 0xfffc26ffffffffff,
        0xde31bdef7bc2ffff, 0xfffffffffffde478, 0x7bdef13ffffcc1ff, 0xffffff791e378c6f,
        0x2fffff09bfffffff, 0xc8f78c6f1bdef7bc, 0x7fffffffffffffff, 0x1bc6f7bdef13ff30,
        0xfffffffffff23de3, 0xef7bc2ffc26fffff, 0xffffd1ef78c637bd, 0xc1fffffffffffff,
        0x7bde318def7bdef1, 0xfffffffffffffff4, 0x9bff]),
    (words [0x0, 0xf8000000, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
        0x370000000000, 0x0, 0xc000000000000000, 0x32, 0x0, 0x30d00000, 0x0, 0x30380000000000, 0x0,
        0x7000000000000000, 0x3000, 0x0, 0x30002c0000, 0x0, 0x30000d0000000000, 0x0,
        0x8000000000000000, 0x300003])⟩

/-- A part of `db8_103`. -/
def db8_103_0 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x1e3878c) (.leaf 0x4120f303a5493e))
      (.leaf 0x1fa3338ccc5)) (.fork (.fork (.leaf 0x414d04d) (.leaf 0x13dc)) (.leaf 0x94a25008b1)))
      (.fork (.fork (.fork (.leaf 0x3580d5e) (.leaf 0xdff)) (.leaf 0x53c93c64108dea32f8941)) (.fork
      (.fork (.leaf 0x1f9b) (.leaf 0x104f)) (.leaf 0x3cd0f2a3a5c8ae)))) (.fork (.fork (.fork (.fork
      (.leaf 0x3314cbf) (.leaf 0x53f104e4130dfb333c94b)) (.leaf 0x8334f3b)) (.fork (.fork
      (.leaf 0x20c4830a0c082fa0bc) (.leaf 0x14fc)) (.leaf 0x830209878f))) (.fork (.fork (.fork
      (.leaf 0x383ce09) (.leaf 0xcd3)) (.leaf 0x15084f70e003350951)) (.fork (.leaf 0x3cec831)
      (.leaf 0x4f98e0a3378959))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x254094e)
      (.leaf 0x5440e0f)) (.leaf 0x7e5cf31)) (.fork (.fork (.leaf 0x53d54f3) (.leaf 0x93e))
      (.leaf 0xdfa37c0d61))) (.fork (.fork (.fork (.leaf 0x37ecdf5) (.leaf 0xce3))
      (.leaf 0x53f93d24138df6332894b)) (.fork (.leaf 0x338c831) (.leaf 0x53e8949)))) (.fork (.fork
      (.fork (.fork (.leaf 0x3364cd3) (.leaf 0x53f093f)) (.leaf 0x1f9d54454f3)) (.fork (.fork
      (.leaf 0x13db) (.leaf 0x20bf)) (.leaf 0xe0e3810d6b))) (.fork (.fork (.fork (.leaf 0x3cecf35)
      (.leaf 0x20c3)) (.leaf 0x15124f98e0a337895b)) (.fork (.leaf 0x37ec949) (.leaf 0x3388cd8))))))
      (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x250493f) (.leaf 0x150637f8cd2))
      (.leaf 0x20cf383cdfb)) (.fork (.fork (.leaf 0x4f4d3d1) (.leaf 0x94a)) (.leaf 0xcce3310c35)))
      (.fork (.fork (.fork (.leaf 0x37c4deb) (.leaf 0x827)) (.leaf 0x14fa4f38949)) (.fork (.fork
      (.leaf 0x20cb) (.leaf 0x13d2)) (.leaf 0xf3a3cc0e97)))) (.fork (.fork (.fork (.fork
      (.leaf 0x333ccc9) (.leaf 0x4149048)) (.leaf 0x1f9f4f9d3c9)) (.fork (.fork (.leaf 0x13c7)
      (.leaf 0xdfa)) (.leaf 0xce23360c3f))) (.fork (.fork (.fork (.leaf 0x3a58e94) (.leaf 0x1f91))
      (.leaf 0x15124f98e0a3378959)) (.fork (.leaf 0x333c949) (.leaf 0x37e8df0))))) (.fork (.fork
      (.fork (.fork (.fork (.leaf 0x30d0c32) (.leaf 0x3ce8f30)) (.leaf 0x830cf31)) (.fork (.fork
      (.leaf 0x1f987e59f947e49f90) (.leaf 0xdf1)) (.leaf 0x10524120e97))) (.fork (.fork (.fork
      (.leaf 0x3814dff) (.leaf 0xcd8)) (.leaf 0x15084f70e00335094f)) (.fork (.leaf 0x383c831)
      (.leaf 0x5418dfe334894f)))) (.fork (.fork (.fork (.fork (.leaf 0x338ccdd) (.leaf 0xe0f))
      (.leaf 0x20cf54454fb)) (.fork (.fork (.leaf 0x1513) (.leaf 0x20c5))
      (.leaf 0x3cd8f2c3a548b0))) (.fork (.fork (.fork (.leaf 0x4125043) (.leaf 0x1509))
      (.leaf 0x94a25008af)) (.fork (.leaf 0x414c949) (.leaf 0x4120f303cb093e))))))

/-- A part of `db8_103`. -/
def db8_103_1 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x22c08ae) (.leaf 0x10483cc093e))
      (.leaf 0x20c53364ccf)) (.fork (.fork (.leaf 0x414d04f) (.leaf 0x941)) (.leaf 0xcce3310c33)))
      (.fork (.fork (.fork (.leaf 0x35a8d68) (.leaf 0xe01)) (.leaf 0x53d13c84110dec3300941)) (.fork
      (.fork (.leaf 0x20bd) (.leaf 0x20c0)) (.leaf 0x3cd8f2c3a5c8b0)))) (.fork (.fork (.fork (.fork
      (.leaf 0x3314cc1) (.leaf 0x3338cc4)) (.leaf 0x1f954f753c9)) (.fork (.fork
      (.leaf 0x20ce83320ca83220c6) (.leaf 0xcce)) (.leaf 0xce23360c3d))) (.fork (.fork (.fork
      (.leaf 0x383ce0b) (.leaf 0xcd5)) (.leaf 0x15104f90e083370959)) (.fork (.leaf 0x331493f)
      (.leaf 0x4f98e0a337895b))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x2568958)
      (.leaf 0x252093e)) (.leaf 0x7e84f3b)) (.fork (.fork (.leaf 0x5425507) (.leaf 0xcc5))
      (.leaf 0x10524120e95))) (.fork (.fork (.fork (.leaf 0x37ecdf7) (.leaf 0xf3b))
      (.leaf 0x15064f68dfe334894f)) (.fork (.leaf 0x3814827) (.leaf 0x13d24138df6332894b)))) (.fork
      (.fork (.fork (.fork (.leaf 0x3364cd5) (.leaf 0x13e63828cde)) (.leaf 0x20bf541d4fd)) (.fork
      (.fork (.leaf 0x14ff) (.leaf 0xccb)) (.leaf 0x3cd0f2a3a548ae))) (.fork (.fork (.fork
      (.leaf 0x3cecf37) (.leaf 0x1506)) (.leaf 0x94824f88af)) (.fork (.leaf 0x412493f)
      (.leaf 0x10483cc0f2c3a5c93e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x252c949)
      (.leaf 0x1510383c959)) (.leaf 0x7e44f31)) (.fork (.fork (.leaf 0x4f9d3e5) (.leaf 0x949))
      (.leaf 0xdfa37c0d5f))) (.fork (.fork (.fork (.leaf 0x37c4ded) (.leaf 0x830))
      (.leaf 0x53f13d04130df4332094b)) (.fork (.fork (.leaf 0x3364827) (.leaf 0x0))
      (.leaf 0x14f24108dea32f8941)))) (.fork (.fork (.fork (.fork (.leaf 0x333cccb)
      (.leaf 0x2528940)) (.leaf 0x20c14f753d3)) (.fork (.fork (.leaf 0x13cf) (.leaf 0x1052))
      (.leaf 0xe0e3810d69))) (.fork (.fork (.fork (.leaf 0x3cb4f2b) (.leaf 0x1f97))
      (.leaf 0x15104f90e08337095b)) (.fork (.leaf 0x37c493f) (.leaf 0x3838e04))))) (.fork (.fork
      (.fork (.fork (.fork (.leaf 0x30f8c3c) (.leaf 0x833ce0f)) (.leaf 0x831cf3b)) (.fork (.fork
      (.leaf 0x1fa27e81f9e7e71f9a) (.leaf 0x1049)) (.leaf 0x830209878d))) (.fork (.fork (.fork
      (.leaf 0x3814e01) (.leaf 0xf30)) (.leaf 0x15064f68dfe3348951)) (.fork (.leaf 0x3cc4827)
      (.leaf 0x5418dfe3348951)))) (.fork (.fork (.fork (.fork (.leaf 0x338ccdf) (.leaf 0xe04))
      (.leaf 0x20c954454fd)) (.fork (.fork (.leaf 0x1f93) (.leaf 0xdf7)) (.leaf 0xf3a3cc0e95)))
      (.fork (.fork (.fork (.leaf 0x4125045) (.leaf 0x4f74941)) (.leaf 0x94824f88b1)) (.fork
      (.leaf 0x1f993364cc5) (.leaf 0x20c0826))))))

/-- A part of `db8_103`. -/
def db8_103_2 : Bank ℕ :=
  .fork db8_103_0 db8_103_1

/-- The clauses of the refutation of the board 8_103. -/
def db8_103 : Bank ℕ :=
  db8_103_2

end RACatalog.S4N0.RA2997
