/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Theory.Bounded2997

/-!
# The board 10_864 of $2997_{3013}$

The board of the chart 864 of the far graphs on 10 vertices, and the clauses of its refutation
(`Solution.Theory.Bounded`): clause `i` is `clauseOf 14 (db10_864.read i)`.
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S4N0.RA2997

open Cslib.RelationAlgebra Bounded

/-- The board 10_864. -/
def board10_864 : Board :=
  ⟨40,
    (words [0x842108410842101, 0x4430886110c28421, 0x8822088220882218, 0x5ad6b58442082820,
        0xf7bdef7bdeb5ad6b, 0xef7bdef7bdef7bde, 0xd6b588410448f7bd, 0xbdef7bdeb5ad6b5a,
        0x7bdef7bdef7bdef7, 0xb588208888f7bdef, 0xef7bdeb5ad6b5ad6, 0xdef7bdef7bdef7bd,
        0x84111088f7bdef7b, 0x7bdeb5ad6b5ad6b5, 0xf7bdef7bdef7bdef, 0x221048f7bdef7bde,
        0xdeb5ad6b5ad6b582, 0xbdef7bdef7bdef7b, 0x5ad0f7bdef7bdef7, 0x31906320c6306d6b,
        0x6f7bdef7bdef2108, 0xd0f7bde31bdef78c, 0x906418c609ad6b5a, 0x7bdef790847bde31,
        0xf7bde31bde31bdef, 0x8318c131ad6b5ad0, 0xc8423def7bde320c, 0x8c6f78c6f7bdef7b,
        0x182631ad6b5ad0f7, 0xf7bdef7bde418c83, 0xef78c6f7bde4211e, 0xc6322d6b5ad031bd,
        0xbdef18c6420c6304, 0x7bdef7908f7bdef7, 0x41ad6b5ad0318c6f, 0x637bde420c6098c6,
        0xde423def7bdef78c, 0xad6b5ad0318c6f7b, 0x7bde319013190831, 0xf7bde318c631bdef,
        0x6b5ad0f7bde31908, 0xc631828318c6422d, 0xbdef7bdef78c6318, 0x5ad0f7bde420c6f7,
        0x304c6420c831ad6b, 0x6f7bc631bdef7bde, 0xd0f7908f7bde318c, 0x8c64210631ad6b5a,
        0x18def7bdef7bde09, 0x423def7bde318c63, 0xef1bdef23def7bc2, 0xffffffff98c1f78d,
        0xffffffffffffffff, 0x1bdef23def7bc6ff, 0xffffff9826f78def, 0xffffffffffffffff,
        0xdef23def7bc4ffff, 0xffff84c6f78def1b, 0xffffffffffffffff, 0x47bdef7bc2ffffff,
        0x60fffff78de37bde, 0xffffffffffffffcc, 0xbdef7bc6ffffffff, 0x7ffff78de37bde47,
        0xffffffffffffcc13, 0xef7bc4ffffffffff, 0xfff78de37bde47bd, 0xffffffffffc2637f,
        0x7bc2ffffffffffff, 0xf1bc6f7bc8f7bdef, 0xffffe6307fffffff, 0xc6ffffffffffffff,
        0xbc6f7bc8f7bdef7b, 0xffe609bffffffff1, 0xffffffffffffffff, 0x6f7bc8f7bdef7bc4,
        0xe131bffffffff1bc, 0xffffffffffffffff, 0x791ef7bdef7bc2ff, 0xffffffffff37bc6f,
        0xfffffffffff3183f, 0x1ef7bdef7bc6ffff, 0xffffffff37bc6f79, 0xfffffffff304dfff,
        0xf7bdef7bc4ffffff, 0xffffff37bc6f791e, 0xfffffff098dfffff, 0xbdef7bc2ffffffff,
        0xffff31bdef23def1, 0xffcc1fffffffffff, 0xef7bc4ffffffffff, 0xff31bdef23def1bd,
        0xc26fffffffffffff, 0x7bc2ffffffffffff, 0x31bde47bde37bdef, 0xffffffffffffffff,
        0xc4ffffffffff307f, 0xbde47bde37bdef7b, 0xffffffffffffff31, 0xffffffffff09bfff,
        0x8f78c6f7bdef7bc2, 0xfffffffffffff78c, 0xfffffcc1ffffffff, 0x78c6f7bdef7bc4ff,
        0xfffffffffff78c8f, 0xfffc26ffffffffff, 0xde31bdef7bc2ffff, 0xfffffffff7906f7b,
        0x7ffffffffffffff, 0x31bdef7bc4fffff3, 0xfffffff7906f7bde, 0xffffffffffffffff,
        0xbdef7bc2fffff09b, 0xfffff23de31bc6f7, 0xffffffffffffffff, 0xef7bc4ffcc1fffff,
        0xfff23de31bc6f7bd, 0xffffffffffffffff, 0x7bc2ffc26fffffff, 0x47bde318def7bdef,
        0xffffffffffffffff, 0xc4307fffffffffff, 0xbde318def7bdef7b, 0xffffffffffffff47,
        0x9bfffffffffffff]),
    (words [0x0, 0x3e00000000000000, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
        0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x724000000000000, 0x0, 0x0, 0x2800000000000000, 0x38, 0x0,
        0x0, 0x1c050, 0x0, 0x0, 0xe009000, 0x0, 0x0, 0x3000c04000, 0x0, 0x0, 0xc000c0800000, 0x0,
        0x0, 0x300002300000000, 0x0, 0x0, 0x10c000000000, 0xc, 0x0, 0xd000000000000, 0x3000, 0x0,
        0xe00000000000000, 0xc00000])⟩

/-- A part of `db10_864`. -/
def db10_864_0 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x3a80e9e) (.leaf 0x18d5))
      (.leaf 0x382363958d5)) (.fork (.fork (.leaf 0x63acf89) (.leaf 0x0)) (.leaf 0x18ea638167b)))
      (.fork (.fork (.fork (.leaf 0x63818de63718da) (.leaf 0x18dd)) (.leaf 0x18d463294eb)) (.fork
      (.leaf 0xe08d741) (.leaf 0xe0895c9)))) (.fork (.fork (.fork (.fork (.leaf 0x59e9678)
      (.leaf 0x1745)) (.leaf 0x110643f1027)) (.fork (.leaf 0x6355107) (.leaf 0x5da175e59ece9e)))
      (.fork (.fork (.fork (.leaf 0x382d) (.leaf 0x18ea)) (.leaf 0xf883df8ea1)) (.fork
      (.leaf 0x38375dbd745) (.leaf 0x44190fc))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x53814de) (.leaf 0x10fd)) (.leaf 0x382363ad8d5)) (.fork (.leaf 0x5d15107)
      (.leaf 0x5da175e59e4e9e))) (.fork (.fork (.fork (.leaf 0x3693) (.leaf 0x18de))
      (.leaf 0x3822da495c9)) (.fork (.leaf 0xe08d747) (.leaf 0xe0d98d5)))) (.fork (.fork (.fork
      (.fork (.leaf 0x5d197445d09740) (.leaf 0x3688)) (.leaf 0x17445ce94e1)) (.fork
      (.leaf 0xda25739) (.leaf 0x3836e0b18d5))) (.fork (.fork (.fork (.leaf 0x6384f7f)
      (.leaf 0xe9f)) (.leaf 0x15c856f94e1)) (.fork (.leaf 0x368963758cb) (.leaf 0x63518ca))))))
      (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x4099024) (.leaf 0x18ca))
      (.leaf 0x3823639d8d5)) (.fork (.leaf 0x5ced0fd) (.leaf 0x3692da2173b))) (.fork (.fork (.fork
      (.leaf 0x63a98e863998e4) (.leaf 0x18e1)) (.leaf 0x3818da215bf)) (.fork (.leaf 0xe08d743)
      (.leaf 0xda2173b)))) (.fork (.fork (.fork (.fork (.leaf 0x5cf173a5ce1736) (.leaf 0x173a))
      (.leaf 0x17445ce94df)) (.fork (.leaf 0xda25737) (.leaf 0x176e5d9167b))) (.fork (.fork (.fork
      (.leaf 0x637cf7f) (.leaf 0xf89)) (.leaf 0x15c856f94df)) (.fork (.leaf 0x3689636d8cb)
      (.leaf 0xda2573a))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x53a94e8) (.leaf 0x1106))
      (.leaf 0x110643f1025)) (.fork (.leaf 0x632d0fd) (.leaf 0x176e5d91679))) (.fork (.fork (.fork
      (.leaf 0x3819) (.leaf 0xf7f)) (.leaf 0xf883df8e9f)) (.fork (.leaf 0x38375da5745)
      (.leaf 0x57215be)))) (.fork (.fork (.fork (.fork (.leaf 0x5d9575f) (.leaf 0x18db))
      (.leaf 0x18d463294e9)) (.fork (.leaf 0xda2573d) (.leaf 0xda215bf))) (.fork (.fork (.fork
      (.leaf 0x63a4f89) (.leaf 0xea1)) (.leaf 0x18ea6381679)) (.fork (.leaf 0x368963858cb)
      (.leaf 0x635567b))))))

/-- The clauses of the refutation of the board 10_864. -/
def db10_864 : Bank ℕ :=
  db10_864_0

end RACatalog.S4N0.RA2997
