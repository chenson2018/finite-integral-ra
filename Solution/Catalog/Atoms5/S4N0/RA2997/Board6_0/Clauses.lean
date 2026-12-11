/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Theory.Bounded2997

/-!
# The board 6_0 of $2997_{3013}$

The board of the chart 0 of the far graphs on 6 vertices, and the clauses of its refutation
(`Solution.Theory.Bounded`): clause `i` is `clauseOf 12 (db6_0.read i)`.
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S4N0.RA2997

open Cslib.RelationAlgebra Bounded

/-- The board 6_0. -/
def board6_0 : Board :=
  ⟨34,
    (words [0x2842108410842101, 0xc2218c2218c2218c, 0x820a082218c2218, 0x7bdef7ad6b5ad611,
        0xf7bdef7bdef7bdef, 0x6b588410448f7bde, 0xdef7bdef7bdeb5ad, 0x3def7bdef7bdef7b,
        0x7ad6b5ad62082222, 0xf7bdef7bdef7bdef, 0x111088f7bdef7bde, 0xdef7bdeb5ad6b584,
        0xbdef7bdef7bdef7b, 0x5ad608884123def7, 0xf7bdef7bdef7ad6b, 0xf7bdef7bdef7bde,
        0x8320c6306d6b5ad, 0xbdef7bdef7bde421, 0x5ad6b43de318c6f7, 0x423def790631826b,
        0xef7bdef7bdef7908, 0xc131ad6b5ad031bd, 0x108f7bdef7bde418, 0x40c6f7bdef7bde42,
        0xf7906098c6b5ad6b, 0x8423def7bdef7bde, 0xd6b5ad031bdef790, 0xbde318c6304c6322,
        0x2108f7bdef7bdef7, 0x42106b5ad6b43de4, 0x6318c631bdef7826, 0xc2423def78c6318c,
        0x8c1f1bdef23def7b, 0xffffffffffffff31, 0xf7bdef1bffffffff, 0xfffcc609bc6f7bc8,
        0xffffffffffffffff, 0xbdef23def7bc6fff, 0xfffffffff304c6f1, 0xf13fffffffffffff,
        0x631bc6f7bc8f7bde, 0xffffffffffffffc2, 0xbdef7bc2ffffffff, 0x18c1fffff37bde47,
        0xfffffffffffffff3, 0xef791ef7bdef1bff, 0xffffcc609bffffcd, 0xbc6fffffffffffff,
        0xffff37bde47bdef7, 0xffffffffff304c6f, 0xef7bdef13fffffff, 0x2631bffffcdef791,
        0xfffffffffffffffc, 0x7bc8f7bdef7bc2ff, 0x318c1ffffffffff3, 0xef1bffffffffffff,
        0xffffcdef23def7bd, 0xfffffcc609bfffff, 0x7bdef7bc6fffffff, 0xffffffffff37bc8f,
        0xfffffffffff304c6, 0xdef23def7bdef13f, 0xc2631bfffffffffc, 0x7bc2ffffffffffff,
        0xfffff3791ef7bdef, 0xf318c1ffffffffff, 0xdef7bdef1bffffff, 0xffffffffffcde47b,
        0xffffffcc609bffff, 0x3791ef7bdef7bc6f, 0x6fffffffffffffff, 0xdef13fffffff304c,
        0xfffffcde47bdef7b, 0xfc2631bfffffffff, 0xf1bdef7bc2ffffff, 0xffffffffffff23de,
        0xff318c1fffffffff, 0xfc8f7bc6f7bdef1b, 0xffffffffffffffff, 0xf7bc6ffcc609bfff,
        0xfffffff23def1bde, 0xc6ffffffffffffff, 0xbc6f7bdef13ff304, 0xffffffffffffc8f7,
        0xffc2631bffffffff, 0xf478c637bdef7bc2, 0xffffffffffffffff, 0xbdef10c1ffffffff,
        0xffffffd1e318def7, 0xffffffffffffffff, 0x9bff]),
    (words [0x0, 0xf8000000000, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
        0x0, 0x0, 0x3d00000000000, 0x0, 0x0, 0xf0800000, 0x0, 0x0, 0x3c02, 0x0, 0xf00080000000000,
        0x0, 0x0, 0x3c000010000, 0x0, 0x3800000000000000, 0x300000])⟩

/-- The clauses of the refutation of the board 6_0. -/
def db6_0 : Bank ℕ :=
  (.fork (.fork (.fork (.fork (.fork (.leaf 0x86a868) (.leaf 0x94a940)) (.leaf 0x94893e869)) (.fork
      (.fork (.leaf 0xe8f93f) (.leaf 0x94b)) (.leaf 0xe98e8edb9))) (.fork (.fork (.fork
      (.leaf 0x94b949) (.leaf 0xe98)) (.leaf 0x94893e86b)) (.fork (.fork (.leaf 0xe99949)
      (.leaf 0x940)) (.leaf 0xe98e8e)))) (.fork (.fork (.fork (.fork (.leaf 0x94193f)
      (.leaf 0xe8f)) (.leaf 0x94a940869)) (.fork (.fork (.leaf 0xe8f941) (.leaf 0x93e))
      (.leaf 0xe98e8edbb))) (.fork (.fork (.fork (.leaf 0xdbadb8) (.leaf 0x949))
      (.leaf 0x94a94086b)) (.fork (.fork (.leaf 0xe9994b) (.leaf 0x0)) (.leaf 0x94893e)))))

end RACatalog.S4N0.RA2997
