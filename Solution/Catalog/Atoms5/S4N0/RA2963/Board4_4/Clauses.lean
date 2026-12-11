/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Theory.Bounded2963

/-!
# The board 4_4 of $2963_{3013}$

The board of the chart 4 of the far graphs on 4 vertices, and the clauses of its refutation
(`Solution.Theory.Bounded`): clause `i` is `clauseOf 13 (db4_4.read i)`.
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S4N0.RA2963

open Cslib.RelationAlgebra Bounded

/-- The board 4_4. -/
def board4_4 : Board :=
  ⟨26,
    (words [0x631a108410842101, 0xc6318c6318c6318c, 0xbdeb5ad6110820a0, 0x7bdef7bdef7bdef7,
        0xf7ad6b588410448f, 0xef7bdef7bdef7bde, 0xdeb5ad620822223d, 0xbdef7bdef7bdef7b,
        0x7ad6b584111088f7, 0xf7bdef7bdef7bdef, 0xeb5ad608884123de, 0xdef7bdef7bdef7bd,
        0x248906d6b5ad0f7b, 0x784420bdef790842, 0x44832b5ad6b43def, 0x2f7bde42108f7bde,
        0x41922d6b5ad01108, 0x908423def784420a, 0xc912b5ad6b43def7, 0xf7bde11082f7bde0,
        0x2f23def7bc642108, 0xfffffffffc84107c, 0x3c8f7bdef1bfffff, 0xfffffffff20822f1,
        0xf23def7bc6ffffff, 0xffffffffc41113c4, 0xc8f7bdef1bffffff, 0xffffffff08884f0b,
        0x7bdef7bc6fffffff, 0xffc84107ffffc5e4, 0xef7bdef1bfffffff, 0xff20822fffff2791,
        0xbdef7bc6ffffffff, 0xfc41113ffffc9e47, 0xf7bdef1bffffffff, 0xf08884fffff1791e,
        0xdef7bc6fffffffff, 0x7ffffffffffc8f0b, 0x7bdef1bffffc8410, 0xfffffffffff23c4f,
        0xef7bc6fffff20822, 0xffffffffffc8f13d, 0xbdef1bffffc41113, 0xffffffffff23c2f7,
        0xf7bc6fffff08884f, 0xffffffffd1e17bde, 0xdef1884107ffffff, 0xffffffff4789ef7b,
        0x7bc620822fffffff, 0xfffffffd1e27bdef, 0xef1841113fffffff, 0xfffffff4785ef7bd,
        0x8884ffffffff]),
    (words [0x0, 0xf8000, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0xf400000000, 0x0,
        0x3c2000000000, 0x0, 0xf001000000000, 0x0, 0x3c0008000000000])⟩

/-- A part of `db4_4`. -/
def db4_4_0 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0xd0066) (.leaf 0x700)) (.leaf 0x1a2e909))
      (.fork (.leaf 0x10e069) (.leaf 0xc1))) (.fork (.fork (.leaf 0xe32717) (.leaf 0x10f876e))
      (.fork (.leaf 0x1d20df) (.leaf 0xf4)))) (.fork (.fork (.fork (.leaf 0x1c00de)
      (.leaf 0x1226909)) (.fork (.leaf 0x19a0b9) (.leaf 0x90f))) (.fork (.fork
      (.leaf 0x491248123c91c) (.leaf 0x69)) (.fork (.leaf 0x287a70b) (.leaf 0x2c7890d))))) (.fork
      (.fork (.fork (.fork (.leaf 0x1700b6) (.leaf 0x2c8290d)) (.fork (.leaf 0x10a07b)
      (.leaf 0xe1))) (.fork (.fork (.leaf 0x4872431214908) (.leaf 0x2420e000eb)) (.fork
      (.leaf 0x1fa0f3) (.leaf 0x1339)))) (.fork (.fork (.fork (.leaf 0xdf66f9)
      (.leaf 0xe24690307163070f)) (.fork (.leaf 0x1ae0c3) (.leaf 0x163b))) (.fork (.fork
      (.leaf 0x121e0eb) (.leaf 0x87)) (.fork (.leaf 0x11fe76f) (.leaf 0x917)))))) (.fork (.fork
      (.fork (.fork (.fork (.leaf 0xf807a) (.leaf 0x266a90d)) (.fork (.leaf 0x2c641ea067)
      (.leaf 0xd7))) (.fork (.fork (.leaf 0x48224092008fe) (.leaf 0x2400df00df)) (.fork
      (.leaf 0x1fe0e1) (.leaf 0xb19)))) (.fork (.fork (.fork (.leaf 0x1e80f2) (.leaf 0x2c7f333))
      (.fork (.leaf 0x4cbc1d60b7) (.leaf 0xe1b))) (.fork (.fork (.leaf 0x133699a4cca66132e)
      (.leaf 0x71)) (.fork (.leaf 0x2c7a701) (.leaf 0x921))))) (.fork (.fork (.fork (.fork
      (.leaf 0x1980ca) (.leaf 0x122a901)) (.fork (.leaf 0x38941ea085) (.leaf 0xe9))) (.fork (.fork
      (.leaf 0x48c2459228912) (.leaf 0x2478e2c0fd)) (.fork (.leaf 0x124271b)
      (.leaf 0x92048e2431210675)))) (.fork (.fork (.fork (.leaf 0xe0a701)
      (.leaf 0x7183871c10df4675)) (.fork (.leaf 0x58ec1d60d5) (.leaf 0xfc))) (.fork (.fork
      (.leaf 0xe2067) (.leaf 0xb9)) (.fork (.leaf 0x1826909) (.leaf 0x909))))))

/-- A part of `db4_4`. -/
def db4_4_1 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0xe4070) (.leaf 0x0)) (.leaf 0x1a42913))
      (.fork (.leaf 0x2c3c1d6067) (.leaf 0xc2))) (.fork (.fork (.leaf 0xe36719) (.leaf 0x10f8674))
      (.fork (.leaf 0x1ea0e1) (.leaf 0x919)))) (.fork (.fork (.fork (.leaf 0x1d40e8)
      (.leaf 0x123e90b)) (.fork (.leaf 0x1ae0b9) (.leaf 0xb0f))) (.fork (.fork (.leaf 0x1246921)
      (.leaf 0x66)) (.fork (.leaf 0x2a8270b) (.leaf 0x2a80917))))) (.fork (.fork (.fork (.fork
      (.leaf 0x1840c0) (.leaf 0x2c8690d)) (.fork (.leaf 0x386c1d6085) (.leaf 0xde))) (.fork (.fork
      (.leaf 0x121a909) (.leaf 0x2448e140f5)) (.fork (.leaf 0x12066fd) (.leaf 0x1645)))) (.fork
      (.fork (.fork (.leaf 0xdfa6fb) (.leaf 0x1644aa050f2670917)) (.fork (.leaf 0x1aa0cb)
      (.leaf 0xff))) (.fork (.fork (.leaf 0x12320f5) (.leaf 0x84)) (.fork (.leaf 0x123a76f)
      (.leaf 0x90c)))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x10c084) (.leaf 0x266e90d))
      (.fork (.leaf 0x10e073) (.leaf 0xd4))) (.fork (.fork (.leaf 0x120a903) (.leaf 0x2410df80df))
      (.fork (.leaf 0x1fe0eb) (.leaf 0xe25)))) (.fork (.fork (.fork (.leaf 0x1fc0fc)
      (.leaf 0xe1a68b304961c705)) (.fork (.leaf 0x4ce41ea0b7) (.leaf 0x132f))) (.fork (.fork
      (.leaf 0x1642b2058fac7963a) (.leaf 0x72)) (.fork (.leaf 0xe16701) (.leaf 0x903))))) (.fork
      (.fork (.fork (.fork (.leaf 0x1ac0d4) (.leaf 0x1246905)) (.fork (.leaf 0x1820b7)
      (.leaf 0xea))) (.fork (.fork (.leaf 0x122e913) (.leaf 0x2488e340fd)) (.fork (.leaf 0x2662701)
      (.leaf 0x4902459218902)))) (.fork (.fork (.fork (.leaf 0xe1e70b) (.leaf 0x92048b243120487d))
      (.fork (.leaf 0x59141ea0d5) (.leaf 0xf3))) (.fork (.fork (.leaf 0xfa069) (.leaf 0xb6)) (.fork
      (.leaf 0x183a913) (.leaf 0x163c))))))

/-- A part of `db4_4`. -/
def db4_4_2 : Bank ℕ :=
  .fork db4_4_0 db4_4_1

/-- The clauses of the refutation of the board 4_4. -/
def db4_4 : Bank ℕ :=
  db4_4_2

end RACatalog.S4N0.RA2963
