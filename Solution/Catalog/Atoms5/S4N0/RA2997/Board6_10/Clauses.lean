/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Theory.Bounded2997

/-!
# The board 6_10 of $2997_{3013}$

The board of the chart 10 of the far graphs on 6 vertices, and the clauses of its refutation
(`Solution.Theory.Bounded`): clause `i` is `clauseOf 12 (db6_10.read i)`.
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S4N0.RA2997

open Cslib.RelationAlgebra Bounded

/-- The board 6_10. -/
def board6_10 : Board :=
  ⟨32,
    (words [0x2842108410842101, 0x863088630886110c, 0x8442082821844308, 0x7bdef7bdeb5ad6b5,
        0xf7bdef7bdef7bdef, 0xeb5ad6b588410448, 0xdef7bdef7bdef7bd, 0x88208888f7bdef7b,
        0x7bdef7bdeb5ad6b5, 0xf7bdef7bdef7bdef, 0xeb5ad6b584111088, 0xdef7bdef7bdef7bd,
        0x82221048f7bdef7b, 0x7bdef7bdeb5ad6b5, 0xf7bdef7bdef7bdef, 0x841906306d6b5ad0,
        0xc631bdef7bdef210, 0xad6b5ad0318def78, 0x790847bde420c609, 0x318c631bdef7bdef,
        0xe320c131ad6b5ad0, 0xdef7908423def7bd, 0x2d6b5ad0f7bc631b, 0x7bdef18c63182632,
        0xf7bdef7908423def, 0xe304c841ad6b5ad0, 0xdef78c6318c637bd, 0x2d6b5ad0f7bc8423,
        0x78c6318c6098c642, 0x4211ef7bdef7bdef, 0x1378def23def7bc2, 0xfffffffffffff98c,
        0x3def7bc6ffffffff, 0xfffff9826378def2, 0xffffffffffffffff, 0x6378def23def7bc4,
        0xfffffffffffff84c, 0xbdef7bc2ffffffff, 0xfcc60ffff31bde47, 0xffffffffffffffff,
        0xf31bde47bdef7bc6, 0xfffffffffcc137ff, 0xbdef7bc4ffffffff, 0xfc2637fff31bde47,
        0xffffffffffffffff, 0xff1bc8f7bdef7bc2, 0xffffcc6307ffffff, 0xbdef7bc6ffffffff,
        0x9bffffffff1bc8f7, 0xffffffffffffcc60, 0xff1bc8f7bdef7bc6, 0xffffcc131bffffff,
        0xbdef7bc4ffffffff, 0x1bffffffff1bc8f7, 0xffffffffffffc263, 0xff791ef1bdef7bc2,
        0xc6307fffffffffff, 0xbdef7bc6fffffffc, 0xffffffffff791ef1, 0xfffffffcc609bfff,
        0xff791ef1bdef7bc6, 0xc131bfffffffffff, 0xbdef7bc4fffffffc, 0xffffffffff791ef1,
        0xfffffffc2631bfff, 0xff23c637bdef7bc2, 0xffffffffffffffff, 0xbdef7bc6fffe6307,
        0xffffffffff23c637, 0xfffe609bffffffff, 0xff23c637bdef7bc4, 0xffffffffffffffff,
        0xbdef7bc2fffe131b, 0xfffffffff47bde31, 0x3183ffffffffffff, 0xf47bde31bdef7bc6,
        0xffffffffffffffff, 0xbdef7bc4304dffff, 0xfffffffff47bde31, 0x98dffffffffffff]),
    (words [0x0, 0x3e00000000, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
        0x0, 0x7a0000000000, 0x0, 0x0, 0x38c00, 0x0, 0x3c040000000000, 0x0, 0x0, 0x3c00040, 0x0,
        0x1c00018000000000, 0x0, 0x0, 0xe00000c0])⟩

/-- The clauses of the refutation of the board 6_10. -/
def db6_10 : Bank ℕ :=
  (.fork (.fork (.fork (.fork (.fork (.leaf 0x112110) (.leaf 0xee0c608a0)) (.fork (.leaf 0xecd88b)
      (.leaf 0xed7))) (.fork (.fork (.leaf 0x8a189f) (.leaf 0x89f)) (.leaf 0x89e89488a7e9))) (.fork
      (.fork (.fork (.leaf 0x88d88b) (.leaf 0xed6c56896)) (.leaf 0xee189f)) (.fork (.fork
      (.leaf 0xc57895) (.leaf 0x897)) (.leaf 0xed6c56896111)))) (.fork (.fork (.fork (.fork
      (.leaf 0x7e87e6) (.leaf 0x89e89488a)) (.fork (.leaf 0xed7895) (.leaf 0x0))) (.fork (.fork
      (.leaf 0xc4d88b) (.leaf 0x894)) (.leaf 0xeccc4c88c))) (.fork (.fork (.fork (.leaf 0x897895)
      (.leaf 0x88b)) (.leaf 0x89e89488a7e7)) (.fork (.fork (.leaf 0xc6189f) (.leaf 0xc57))
      (.leaf 0xed6c56896113)))))

end RACatalog.S4N0.RA2997
