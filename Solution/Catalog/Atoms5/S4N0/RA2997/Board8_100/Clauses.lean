/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Theory.Bounded2997

/-!
# The board 8_100 of $2997_{3013}$

The board of the chart 100 of the far graphs on 8 vertices, and the clauses of its refutation
(`Solution.Theory.Bounded`): clause `i` is `clauseOf 14 (db8_100.read i)`.
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S4N0.RA2997

open Cslib.RelationAlgebra Bounded

/-- The board 8_100. -/
def board8_100 : Board :=
  ⟨32,
    (words [0x842108410842101, 0x86110c22088220a1, 0x8442082820882208, 0x7bdef7ad6b5ad6b5,
        0xf7bdef7bdef7bdef, 0x6b5ad6b588410448, 0xdef7bdef7bdef7ad, 0x88208888f7bdef7b,
        0x7bdef7ad6b5ad6b5, 0xf7bdef7bdef7bdef, 0x6b5ad6b584111088, 0xdef7bdef7bdef7ad,
        0x82221048f7bdef7b, 0x7bdef7ad6b5ad6b5, 0xf7bdef7bdef7bdef, 0x6420c6306d6b5ad0,
        0xc637bdef7bde4210, 0xad6b5ad031bde318, 0x7908f7908320c609, 0x318c6f78c637bdef,
        0x8418c131ad6b5ad0, 0xdef7bde423def790, 0xad6b5ad0318c631b, 0x7bdef78c84182631,
        0xf78c631bdef2108f, 0x6304c6422d6b5ad0, 0x847bdef78c6318c, 0x2d6b5ad0f7bdef79,
        0x1bde318c60990832, 0xf7bde423def18c63, 0x13190841ad6b5ad0, 0xdef18c6318c6f78c,
        0x2d6b5ad0f7908f7b, 0x18c631826318c842, 0x423def7bdef7bde3, 0xe31bdef23def7bc2,
        0xffffffffffff304d, 0x3def7bc4ffffffff, 0xffff098de31bdef2, 0xffffffffffffffff,
        0x6f1bde47bdef7bc2, 0xfffffffffcc1ffcc, 0xbdef7bc4ffffffff, 0xfc26ffcc6f1bde47,
        0xffffffffffffffff, 0x637bc8f7bdef7bc2, 0xfffffff307ffffcc, 0xbdef7bc4ffffffff,
        0x9bffffcc637bc8f7, 0xfffffffffffffff0, 0x63791ef7bdef7bc2, 0xfff98c1ffffffffc,
        0xbdef7bc6ffffffff, 0xfffffffc63791ef7, 0xfffffffffff9826f, 0x63791ef7bdef7bc4,
        0xfff84c6ffffffffc, 0xbdef7bc2ffffffff, 0xfffffffdef23de31, 0xfffffffcc60fffff,
        0xef23de31bdef7bc6, 0xc137fffffffffffd, 0xbdef7bc4fffffffc, 0xfffffffdef23de31,
        0xfffffffc2637ffff, 0xe478c6f1bdef7bc2, 0xfffffffffffffffd, 0xbdef7bc4fffff307,
        0xfffffffde478c6f1, 0xfffff09bffffffff, 0x8f78c637bdef7bc2, 0xfffffffffffffffc,
        0xbdef7bc4ffcc1fff, 0xfffffffc8f78c637, 0xffc26fffffffffff, 0xef7bc631bdef7bc2,
        0xffffffffffffffd1, 0xbdef7bc4307fffff, 0xffffffd1ef7bc631, 0x9bfffffffffffff]),
    (words [0x0, 0x3e00000000, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
        0x0, 0xec0000000000, 0x0, 0x0, 0x33400, 0x0, 0xc380000000000, 0x0, 0x0, 0x701800, 0x0,
        0x38000c000000000, 0x0, 0x0, 0xc000340, 0x0, 0x3000038000000000, 0x0, 0x0, 0xc00001c0])⟩

/-- A part of `db8_100`. -/
def db8_100_0 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x1ff07fa) (.leaf 0x866100b))
      (.leaf 0x21a13684d8d)) (.fork (.fork (.leaf 0x45ad165) (.leaf 0x22e9))
      (.leaf 0x164454109cb))) (.fork (.fork (.fork (.leaf 0x36acda5) (.leaf 0x8aa))
      (.leaf 0x22db4f6d3d1)) (.fork (.fork (.leaf 0x1667) (.leaf 0x114c)) (.leaf 0xeea3b80e3d))))
      (.fork (.fork (.fork (.fork (.leaf 0x33c8cf0) (.leaf 0x3658d8c)) (.leaf 0x8b8ceeb)) (.fork
      (.fork (.leaf 0x22e08b7a2dc8b6a2d8) (.leaf 0x1289)) (.leaf 0x11564530e47))) (.fork (.fork
      (.fork (.leaf 0x3e18f84) (.leaf 0xeea)) (.leaf 0x13d24a491523648891)) (.fork
      (.leaf 0x3bac8a9) (.leaf 0x4a491523648891))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x22ac8a9) (.leaf 0x22a089e)) (.leaf 0x8664ee1)) (.fork (.fork (.leaf 0x4f253c7)
      (.leaf 0x12a5)) (.leaf 0x9d42728933))) (.fork (.fork (.fork (.leaf 0x3b84edb) (.leaf 0xee1))
      (.leaf 0x13c84a211483620887)) (.fork (.fork (.leaf 0x22e7) (.leaf 0x0))
      (.leaf 0x86aa1a040249cc)))) (.fork (.fork (.fork (.fork (.leaf 0x365cd91) (.leaf 0x22a88a0))
      (.leaf 0x21a14a65289)) (.fork (.fork (.leaf 0x13d3) (.leaf 0xd97)) (.leaf 0x8aa22807fd)))
      (.fork (.fork (.fork (.leaf 0x455d151) (.leaf 0xee5)) (.leaf 0x4f6929a4568eda36688a1)) (.fork
      (.leaf 0x365c9d5) (.leaf 0x12a64598ee636988ab)))))) (.fork (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x2248890) (.leaf 0x27509ca)) (.leaf 0x22e13684d97)) (.fork (.fork (.leaf 0x4a4d291)
      (.leaf 0x1167)) (.leaf 0x1666549916636989e7))) (.fork (.fork (.fork (.leaf 0x38f0e3a)
      (.leaf 0x89e)) (.leaf 0x21ab549d505)) (.fork (.fork (.leaf 0x21a3) (.leaf 0xd89))
      (.leaf 0x116a4580f87)))) (.fork (.fork (.fork (.fork (.leaf 0x3634d87) (.leaf 0x13c64518d86))
      (.leaf 0x21994a65289)) (.fork (.fork (.leaf 0x1287) (.leaf 0x9cb)) (.leaf 0x8aa22807fb)))
      (.fork (.fork (.fork (.leaf 0x4535147) (.leaf 0xda5)) (.leaf 0x13d24a491523648893)) (.fork
      (.leaf 0x45ac8a9) (.leaf 0x4a6089f))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x27349cb)
      (.leaf 0x455914c)) (.leaf 0x86a4eeb)) (.fork (.fork (.leaf 0x21a0867a19c866a198)
      (.leaf 0x1526)) (.leaf 0xd963630cf3))) (.fork (.fork (.fork (.leaf 0x3bacee5) (.leaf 0x1298))
      (.leaf 0x13c84a211483620889)) (.fork (.leaf 0x36ac8a9) (.leaf 0x4f191463618887)))) (.fork
      (.fork (.fork (.fork (.leaf 0x3684d9b) (.leaf 0x36348a1)) (.leaf 0x22dd4a75293)) (.fork
      (.fork (.leaf 0x13e7) (.leaf 0x13c6)) (.leaf 0xdaa3680cfd))) (.fork (.fork (.fork
      (.leaf 0x458515b) (.leaf 0x21a9)) (.leaf 0x4f912a44590ee436908ab)) (.fork (.leaf 0x45349cb)
      (.leaf 0x549916636989e5))))))

/-- A part of `db8_100`. -/
def db8_100_1 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x2220886) (.leaf 0x3ba8ee0))
      (.leaf 0x21ab36acd8d)) (.fork (.fork (.leaf 0x45ad167) (.leaf 0x1165))
      (.leaf 0x1666549916636989e5))) (.fork (.fork (.fork (.leaf 0x36acda7) (.leaf 0x8a9))
      (.leaf 0x22e54f953d1)) (.fork (.fork (.leaf 0x219b) (.leaf 0x13c9)) (.leaf 0x116a4580f85))))
      (.fork (.fork (.fork (.fork (.leaf 0x33f0cfa) (.leaf 0x4f412904540d90)) (.leaf 0x8ba4eeb))
      (.fork (.fork (.leaf 0x22ea8ba22e68b922e2) (.leaf 0x4f189d5)) (.leaf 0x8a822787fb))) (.fork
      (.fork (.fork (.leaf 0x403100a4021006) (.leaf 0x116a)) (.leaf 0x13d04a411503640893)) (.fork
      (.leaf 0x458489f) (.leaf 0x4a491523648893))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x24c8930) (.leaf 0x45a9160)) (.leaf 0x867cee1)) (.fork (.fork (.leaf 0x4f753db)
      (.leaf 0x13e4)) (.leaf 0xd963630cf1))) (.fork (.fork (.fork (.leaf 0x3b84edd) (.leaf 0x1161))
      (.leaf 0x13c64a191463618889)) (.fork (.leaf 0x368489f) (.leaf 0x21a2866100b)))) (.fork (.fork
      (.fork (.fork (.leaf 0x365cd93) (.leaf 0x4f212884520d88)) (.leaf 0x21a74a9d289)) (.fork
      (.fork (.leaf 0x13d9) (.leaf 0x1157)) (.leaf 0xdaa3680cfb))) (.fork (.fork (.fork
      (.leaf 0x455d153) (.leaf 0xee7)) (.leaf 0x4f7129c4570edc36708a1)) (.fork (.leaf 0x40349cb)
      (.leaf 0x54109cb)))))) (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x228489f)
      (.leaf 0x21aa868100c40289cc)) (.leaf 0x22eb36acd97)) (.fork (.fork (.leaf 0x4a9d2a5)
      (.leaf 0x12a6)) (.leaf 0x9d42728931))) (.fork (.fork (.fork (.leaf 0x3918e44) (.leaf 0xda1))
      (.leaf 0x13c64a191463618887)) (.fork (.fork (.leaf 0x22d9) (.leaf 0x1148))
      (.leaf 0x86aa1a0401c9cc)))) (.fork (.fork (.fork (.fork (.leaf 0x3634d89) (.leaf 0x36a8da0))
      (.leaf 0x219d4a75289)) (.fork (.fork (.leaf 0x129b) (.leaf 0x9d4)) (.leaf 0x8a822787fd)))
      (.fork (.fork (.fork (.leaf 0x4535149) (.leaf 0xda7)) (.leaf 0x13d84a6089f)) (.fork
      (.leaf 0x36349cb) (.leaf 0x13da4568eda36688a1))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x27989e4) (.leaf 0x12924548d92)) (.leaf 0x8b7cee1)) (.fork (.fork
      (.leaf 0x21aa86a21a686921a2) (.leaf 0x4a249cb)) (.leaf 0x11564530e45))) (.fork (.fork (.fork
      (.leaf 0x3bacee7) (.leaf 0xdaa)) (.leaf 0x13d04a411503640891)) (.fork (.leaf 0x3b8489f)
      (.leaf 0x4f191463618889)))) (.fork (.fork (.fork (.fork (.leaf 0x3684d9d) (.leaf 0x8a1))
      (.leaf 0x21a54f953c7)) (.fork (.fork (.leaf 0x1645) (.leaf 0xd8c)) (.leaf 0xeea3b80e3b)))
      (.fork (.fork (.fork (.leaf 0x458515d) (.leaf 0x22e3)) (.leaf 0x4f992a64598ee636988ab))
      (.fork (.leaf 0x455c9d5) (.leaf 0x549916636989e7))))))

/-- A part of `db8_100`. -/
def db8_100_2 : Bank ℕ :=
  .fork db8_100_0 db8_100_1

/-- The clauses of the refutation of the board 8_100. -/
def db8_100 : Bank ℕ :=
  db8_100_2

end RACatalog.S4N0.RA2997
