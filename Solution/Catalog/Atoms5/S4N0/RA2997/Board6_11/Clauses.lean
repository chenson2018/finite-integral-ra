/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Theory.Bounded2997

/-!
# The board 6_11 of $2997_{3013}$

The board of the chart 11 of the far graphs on 6 vertices, and the clauses of its refutation
(`Solution.Theory.Bounded`): clause `i` is `clauseOf 12 (db6_11.read i)`.
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S4N0.RA2997

open Cslib.RelationAlgebra Bounded

/-- The board 6_11. -/
def board6_11 : Board :=
  ⟨32,
    (words [0x2842108410842101, 0x8630886110c2218c, 0x8442082821844308, 0x7bdef7bdeb5ad6b5,
        0xf7bdef7bdef7bdef, 0xeb5ad6b588410448, 0xdef7bdef7bdef7bd, 0x88208888f7bdef7b,
        0x7bdef7bdeb5ad6b5, 0xf7bdef7bdef7bdef, 0xeb5ad6b584111088, 0xdef7bdef7bdef7bd,
        0x82221048f7bdef7b, 0x7bdef7bdeb5ad6b5, 0xf7bdef7bdef7bdef, 0x831906306d6b5ad0,
        0xc631bdef7bde4210, 0xad6b5ad0f7bdef78, 0x2108f7bde420c609, 0x318c631bdef7bdef,
        0xe420c131ad6b5ad0, 0xdef790847bdef7bd, 0x2d6b5ad0318c631b, 0x7bde318c63182632,
        0xf7bdef7908423def, 0xe304c841ad6b5ad0, 0xdef78c6318c6f7bd, 0xad6b5ad0f7bc8423,
        0x18c6f7bde098c841, 0x4211ef7bdef78c63, 0x1f78def23def7bc2, 0xffffffffffff318c,
        0x3def7bc6ffffffff, 0xffff31826f78def2, 0xffffffffffffffff, 0x6f78def23def7bc6,
        0xffffffffffff304c, 0x3def7bc4ffffffff, 0xffff098c6f78def2, 0xffffffffffffffff,
        0xf31bde47bdef7bc2, 0xffffffff98c1ffff, 0xbdef7bc6ffffffff, 0x9826fffff31bde47,
        0xffffffffffffffff, 0xf31bde47bdef7bc4, 0xffffffff84c6ffff, 0xbdef7bc2ffffffff,
        0xfffffffff31bc8f7, 0xffffffffffffcc60, 0xf31bc8f7bdef7bc6, 0xffffcc137fffffff,
        0xbdef7bc4ffffffff, 0x7ffffffff31bc8f7, 0xffffffffffffc263, 0xff791ef1bdef7bc2,
        0xc6307fffffffffff, 0xbdef7bc6fffffffc, 0xffffffffff791ef1, 0xfffffffcc609bfff,
        0xff791ef1bdef7bc6, 0xc131bfffffffffff, 0xbdef7bc4fffffffc, 0xffffffffff791ef1,
        0xfffffffc2631bfff, 0xff23c637bdef7bc2, 0xffffffffffffffff, 0xbdef7bc6fffe6307,
        0xffffffffff23c637, 0xfffe609bffffffff, 0xff23c637bdef7bc4, 0xffffffffffffffff,
        0xbdef7bc2fffe131b, 0xfffffffff47bc637, 0x3183ffffffffffff, 0xf47bc637bdef7bc6,
        0xffffffffffffffff, 0xbdef7bc4304dffff, 0xfffffffff47bc637, 0x98dffffffffffff]),
    (words [0x0, 0x3e00000000, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
        0x0, 0xf20000000000, 0x0, 0x0, 0x70c00, 0x0, 0x380c0000000000, 0x0, 0x0, 0x3c00040, 0x0,
        0x1c00018000000000, 0x0, 0x0, 0xe0000180])⟩

/-- A part of `db6_11`. -/
def db6_11_0 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x112110) (.leaf 0xedb))
      (.leaf 0xedaed0ec6cf1)) (.fork (.leaf 0xeddedb) (.leaf 0xedcedaed7))) (.fork (.fork
      (.leaf 0xc61c5f) (.leaf 0xedcedaed2ed0cf1)) (.fork (.leaf 0xc57895) (.leaf 0x88b)))) (.fork
      (.fork (.fork (.leaf 0x8a189f) (.leaf 0xeccc4c88c)) (.fork (.leaf 0xc4b88d) (.leaf 0xc55)))
      (.fork (.fork (.leaf 0xecdec9) (.leaf 0xedced2ec8)) (.fork (.leaf 0x89e89488a7e7)
      (.leaf 0xed7))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x88d88b) (.leaf 0x0))
      (.leaf 0xedaed0ec6cf3)) (.fork (.leaf 0xee1edd) (.leaf 0xee089f))) (.fork (.fork
      (.leaf 0xec9ec7) (.leaf 0xc5ec54c4a)) (.fork (.leaf 0xc5f8a1) (.leaf 0xec7)))) (.fork (.fork
      (.fork (.leaf 0xc4dc4b) (.leaf 0xed6c56896113)) (.fork (.leaf 0xc55895) (.leaf 0xc5f)))
      (.fork (.fork (.leaf 0xed7ed1) (.leaf 0xedcedaecd)) (.fork (.leaf 0xc5ec54c4aba7)
      (.leaf 0x89e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x7e87e6) (.leaf 0xedd))
      (.leaf 0xedced2ec8cf1)) (.fork (.leaf 0xee1edb) (.leaf 0x89e89488a))) (.fork (.fork
      (.leaf 0xcf2cf0) (.leaf 0xedcedaed2ed0)) (.fork (.leaf 0xc5f89f) (.leaf 0xecc)))) (.fork
      (.fork (.fork (.leaf 0xba8ba6) (.leaf 0xed6c56896111)) (.fork (.leaf 0xc4d88b)
      (.leaf 0xecc88b))) (.fork (.fork (.leaf 0xed3ed1) (.leaf 0xedaed0ec6)) (.fork
      (.leaf 0x89e89488a7e9) (.leaf 0x895))))) (.fork (.fork (.fork (.fork (.leaf 0x897895)
      (.leaf 0xedced2ec8cf3)) (.fork (.leaf 0xc4b88b) (.leaf 0xedac55))) (.fork (.fork
      (.leaf 0xecdec7) (.leaf 0xeccc4b)) (.fork (.leaf 0xc6189f) (.leaf 0xec9)))) (.fork (.fork
      (.fork (.leaf 0xc57c55) (.leaf 0xee0c608a0)) (.fork (.leaf 0xc55897) (.leaf 0xc4a))) (.fork
      (.fork (.leaf 0xed7ed3) (.leaf 0xed6c56896)) (.fork (.leaf 0xc5ec54c4aba9) (.leaf 0xee0))))))

/-- The clauses of the refutation of the board 6_11. -/
def db6_11 : Bank ℕ :=
  db6_11_0

end RACatalog.S4N0.RA2997
