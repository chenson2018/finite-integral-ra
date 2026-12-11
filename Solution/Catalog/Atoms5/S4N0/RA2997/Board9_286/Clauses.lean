/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Theory.Bounded2997

/-!
# The board 9_286 of $2997_{3013}$

The board of the chart 286 of the far graphs on 9 vertices, and the clauses of its refutation
(`Solution.Theory.Bounded`): clause `i` is `clauseOf 14 (db9_286.read i)`.
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S4N0.RA2997

open Cslib.RelationAlgebra Bounded

/-- The board 9_286. -/
def board9_286 : Board :=
  ⟨34,
    (words [0x842108410842101, 0x8220882218441421, 0x820a08220882208, 0x7bd6b5ad6b5ad611,
        0xf7bdef7bdef7bdef, 0x6b588410448f7bde, 0xdef7bdef5ad6b5ad, 0x3def7bdef7bdef7b,
        0x5ad6b5ad62082222, 0xf7bdef7bdef7bd6b, 0x111088f7bdef7bde, 0xdef5ad6b5ad6b584,
        0xbdef7bdef7bdef7b, 0x5ad608884123def7, 0xf7bdef7bd6b5ad6b, 0xf7bdef7bdef7bde,
        0xc841906306d6b5ad, 0xbde31bdef7bc8418, 0x5ad6b43def78c631, 0x47bc6320c831826b,
        0xe31bde31bdef7908, 0xc131ad6b5ad0f7bd, 0x908f7bdef1908418, 0x43de318c631bdef7,
        0x418c6098c8b5ad6b, 0xef7908f7bdef18c8, 0xd6b5ad0318c6f7bd, 0x8def2106304c641a,
        0x1bdef7908f7bde31, 0x320c8b5ad6b40c63, 0xe31bdef18c831826, 0xd031bdef7908f7bd,
        0x8c1318c8422d6b5a, 0x7bdef78c6318c631, 0xb5ad6b43def7908f, 0xef7bc6098c8420c6,
        0x8f7bde318c631bd, 0x10631ad6b5ad0f79, 0x1bdef7bdef04c642, 0xf0908f7bde318c63,
        0xef18de37bc8f7bde, 0xfffffffffffff983, 0x3def7bc4ffffffff, 0xffe137bc6378def2,
        0xffffffffffffffff, 0x6f791ef7bdef0bff, 0xffffcc60fffef1bc, 0xbc6fffffffffffff,
        0xfbc6f1bde47bdef7, 0xffffffffff304dff, 0xef7bdef13fffffff, 0x2637ffef1bc6f791,
        0xfffffffffffffffc, 0x7bc8f7bdef7bc2ff, 0xffcc1fffffff8c63, 0xef13ffffffffffff,
        0xfe318def23def7bd, 0xffffffff09bfffff, 0x1bdef7bc2fffffff, 0xffffff98def791ef,
        0xfffffffffff307ff, 0xde47bc6f7bdef13f, 0xc26ffffffffe637b, 0x7bc2ffffffffffff,
        0xf98def23de37bdef, 0xfffcc1ffffffffff, 0xdef7bdef13ffffff, 0xffffffe637bc8f78,
        0xfffffffff09bffff, 0x47bc6f1bdef7bc2f, 0xffffffffffff9bde, 0xdef13fffffff307f,
        0xfe6f791ef1bc6f7b, 0xfc26ffffffffffff, 0x31bdef7bc2ffffff, 0xffffffffbc8f7bc6,
        0xffffcc1fffffffff, 0x3def18c6f7bdef13, 0xfffffffffffffef2, 0xf7bc2fffff09bfff,
        0xfff91ef18c6f7bde, 0xffffffffffffffff, 0xbdef7bdef13ff307, 0xffffffffe47bc631,
        0xffc26fffffffffff, 0xe318def7bdef7bc2, 0xfffffffffffffa3d, 0xbdef10c1ffffffff,
        0xffe8f78c637bdef7, 0xffffffffffffffff, 0x9bff]),
    (words [0x0, 0xf8000000000, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
        0x0, 0x0, 0x6680000000000, 0x0, 0x0, 0xe1400000, 0x0, 0x0, 0xc0e, 0x0, 0xc0604000000000,
        0x0, 0x0, 0xc01820000, 0x0, 0x1400000000000000, 0xc004, 0x0, 0xc00007000000000, 0x0, 0x0,
        0xc000070000, 0x0, 0x3800000000000000, 0xc0000])⟩

/-- A part of `db9_286`. -/
def db9_286_0 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x2108840) (.leaf 0x27c644e4be22a3893a))
      (.leaf 0x4504bf3)) (.fork (.fork (.leaf 0x3f1cfc3) (.leaf 0x13c3)) (.leaf 0xd1e3450c71)))
      (.fork (.fork (.fork (.leaf 0x2cc0b2e) (.leaf 0x59915103f00d18)) (.leaf 0x2bcf99f6671))
      (.fork (.fork (.leaf 0x168f) (.leaf 0xfb9)) (.leaf 0xa9e2a509dd)))) (.fork (.fork (.fork
      (.fork (.leaf 0x252c947) (.leaf 0xaf3d139)) (.leaf 0x99c53b5)) (.fork (.fork
      (.leaf 0x544d511) (.leaf 0x2674)) (.leaf 0x9f1a67244e4be22a3893a))) (.fork (.fork (.fork
      (.leaf 0x3454d0f) (.leaf 0xbf3)) (.leaf 0x165c5420fb83440913)) (.fork (.fork
      (.leaf 0x54cc941) (.leaf 0x9eb)) (.leaf 0x5968fb63438915))))) (.fork (.fork (.fork (.fork
      (.fork (.leaf 0x247891c) (.leaf 0x4509138)) (.leaf 0x4f04d1f)) (.fork (.fork
      (.leaf 0x44e5137) (.leaf 0x1533)) (.leaf 0x1510541908b2ce09e4))) (.fork (.fork (.fork
      (.leaf 0x2fa4be5) (.leaf 0x1140)) (.leaf 0x9f427a8843)) (.fork (.fork (.leaf 0x27d3)
      (.leaf 0x165d)) (.leaf 0x114244e107f)))) (.fork (.fork (.fork (.fork (.leaf 0x2a54a8f)
      (.leaf 0x2d20b3e)) (.leaf 0x9f3d3c3)) (.fork (.fork (.leaf 0xaf3abcc) (.leaf 0xfbc))
      (.leaf 0x9f4a67e450cbee2a68946))) (.fork (.fork (.fork (.leaf 0x3c60f16) (.leaf 0xa94))
      (.leaf 0x16665448fc2346891d)) (.fork (.fork (.leaf 0x4504a9f) (.leaf 0x9f1))
      (.leaf 0x544108b2ce09e4)))))) (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x2220886)
      (.leaf 0x267e450cbee2a68946)) (.leaf 0x16932fccb49)) (.fork (.fork (.leaf 0x4229088)
      (.leaf 0x93d)) (.leaf 0xfc63ef0f19))) (.fork (.fork (.fork (.leaf 0x2d24b45) (.leaf 0x2bcc))
      (.leaf 0x2bcd9f3e7c9)) (.fork (.fork (.leaf 0x267b) (.leaf 0x5971508))
      (.leaf 0xbf22fa0b31)))) (.fork (.fork (.fork (.fork (.leaf 0x27ac9e5) (.leaf 0x3f18fbc))
      (.leaf 0x9f3d3bd)) (.fork (.fork (.leaf 0x597565b) (.leaf 0xfc7)) (.leaf 0x27ce99e9141)))
      (.fork (.fork (.fork (.leaf 0x347cd19) (.leaf 0x1138)) (.leaf 0x165c5420fb83440915)) (.fork
      (.fork (.leaf 0x5a4494b) (.leaf 0x9f4)) (.leaf 0x5448fc2346891f))))) (.fork (.fork (.fork
      (.fork (.fork (.leaf 0x250493d) (.leaf 0x2a78a94)) (.leaf 0x4f04fc7)) (.fork (.fork
      (.leaf 0x4ee13b64ed13b2) (.leaf 0xbe5)) (.leaf 0x166659710952d109f0))) (.fork (.fork (.fork
      (.leaf 0x2fccbef) (.leaf 0x94b)) (.leaf 0xb482cf884d)) (.fork (.fork (.leaf 0x450494b)
      (.leaf 0x1531)) (.leaf 0x114244e1081)))) (.fork (.fork (.fork (.fork (.leaf 0x2a7ca99)
      (.leaf 0x27d09ea)) (.leaf 0x27d15a35665)) (.fork (.fork (.leaf 0x152f) (.leaf 0xd11))
      (.leaf 0x94a2500889))) (.fork (.fork (.fork (.leaf 0x3ef4fb9) (.leaf 0x13bd))
      (.leaf 0x16665448fc2346891f)) (.fork (.fork (.leaf 0x16932a7c9f5) (.leaf 0x0))
      (.leaf 0x59710952d109f0))))))

/-- A part of `db9_286`. -/
def db9_286_1 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x213084a) (.leaf 0x9f39141))
      (.leaf 0x15352fa4b3f)) (.fork (.fork (.leaf 0x420107e) (.leaf 0x27c9)) (.leaf 0xfc63ef0f17)))
      (.fork (.fork (.fork (.leaf 0x2cfcb39) (.leaf 0x2bcf)) (.leaf 0x2bcf9f3e7c7)) (.fork (.fork
      (.leaf 0x2673) (.leaf 0x165c2d109f0)) (.leaf 0xbf22fa0b2f)))) (.fork (.fork (.fork (.fork
      (.leaf 0x27709da) (.leaf 0x3478d14)) (.leaf 0x99c53b9)) (.fork (.fork
      (.leaf 0x153454c953054b952c) (.leaf 0xd1f)) (.leaf 0x9f2267444e4be42a4093c))) (.fork (.fork
      (.fork (.leaf 0x3454d11) (.leaf 0x27ce)) (.leaf 0x165a5418fb63438915)) (.fork (.fork
      (.leaf 0x5a2c94b) (.leaf 0xb3f)) (.leaf 0x5448fc2346891d))))) (.fork (.fork (.fork (.fork
      (.fork (.leaf 0x250493b) (.leaf 0x2528940)) (.leaf 0x4edcfbd)) (.fork (.fork
      (.leaf 0x450d141) (.leaf 0xa91)) (.leaf 0x166659710932d109f0))) (.fork (.fork (.fork
      (.leaf 0x2fccbed) (.leaf 0x1143)) (.leaf 0xb482cf884b)) (.fork (.fork (.leaf 0x44dc941)
      (.leaf 0x1508)) (.leaf 0x114044d9081)))) (.fork (.fork (.fork (.fork (.leaf 0x2a54a91)
      (.leaf 0x15123f08d1a)) (.leaf 0x267554c5509)) (.fork (.fork (.leaf 0x1507) (.leaf 0xd0f))
      (.leaf 0x94a2500887))) (.fork (.fork (.fork (.leaf 0x3ef4fb7) (.leaf 0xbe8))
      (.leaf 0x16645440fc0346091f)) (.fork (.fork (.leaf 0x15352a549eb) (.leaf 0xb45))
      (.leaf 0x59710932d109f0)))))) (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x2450912)
      (.leaf 0x4501136)) (.leaf 0x4edcd15)) (.fork (.fork (.leaf 0x4251092) (.leaf 0x152d))
      (.leaf 0x151054190892ce09e4))) (.fork (.fork (.fork (.leaf 0x2fa4be3) (.leaf 0x1137))
      (.leaf 0x9f427a8841)) (.fork (.fork (.leaf 0x27c5) (.leaf 0x165a)) (.leaf 0x114044d907f))))
      (.fork (.fork (.fork (.fork (.leaf 0x27d49f1) (.leaf 0x15102ce09e4)) (.leaf 0x9f3d3bf))
      (.fork (.fork (.leaf 0x16925a4168e5a3168a) (.leaf 0xd14)) (.leaf 0x9f4267c450cbec2a60944)))
      (.fork (.fork (.fork (.leaf 0x347cd1b) (.leaf 0x940)) (.leaf 0x16645440fc0346091d)) (.fork
      (.fork (.leaf 0x44dca95) (.leaf 0xb48)) (.leaf 0x54410892ce09e4))))) (.fork (.fork (.fork
      (.fork (.fork (.leaf 0x252c945) (.leaf 0x2fc8be8)) (.leaf 0x99c53b3)) (.fork (.fork
      (.leaf 0x4f093c04ef93bc) (.leaf 0x13c0)) (.leaf 0x27c499c1137))) (.fork (.fork (.fork
      (.leaf 0x31c0c6e) (.leaf 0xa9f)) (.leaf 0x165a5418fb63438913)) (.fork (.fork
      (.leaf 0x54b4941) (.leaf 0x1534)) (.leaf 0x5968fb63438913)))) (.fork (.fork (.fork (.fork
      (.leaf 0x2a7ca9b) (.leaf 0x5a4d137)) (.leaf 0x2bcd99fe671)) (.fork (.fork (.leaf 0x1667)
      (.leaf 0xfb7)) (.leaf 0xa9e2a509db))) (.fork (.fork (.fork (.leaf 0x3f1cfc1) (.leaf 0x13bf))
      (.leaf 0xd1e3450c6f)) (.fork (.leaf 0x44dcbe9) (.leaf 0x99c1137))))))

/-- A part of `db9_286`. -/
def db9_286_2 : Bank ℕ :=
  .fork db9_286_0 db9_286_1

/-- The clauses of the refutation of the board 9_286. -/
def db9_286 : Bank ℕ :=
  db9_286_2

end RACatalog.S4N0.RA2997
