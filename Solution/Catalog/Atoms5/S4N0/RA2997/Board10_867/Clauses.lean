/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Theory.Bounded2997

/-!
# The board 10_867 of $2997_{3013}$

The board of the chart 867 of the far graphs on 10 vertices, and the clauses of its refutation
(`Solution.Theory.Bounded`): clause `i` is `clauseOf 13 (db10_867.read i)`.
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S4N0.RA2997

open Cslib.RelationAlgebra Bounded

/-- The board 10_867. -/
def board10_867 : Board :=
  ⟨38,
    (words [0x842108410842101, 0x4411044110c28421, 0x822088220886110, 0x5ad6b5ad6110820a,
        0xf7bdef7bdef7ad6b, 0x8f7bdef7bdef7bde, 0xd6b5ad6b58841044, 0xbdef7bdef7bdeb5a,
        0x23def7bdef7bdef7, 0xb5ad6b5ad6208222, 0xef7bdef7bdef7ad6, 0x88f7bdef7bdef7bd,
        0xad6b5ad6b5841110, 0x7bdef7bdef7bdeb5, 0x123def7bdef7bdef, 0x6b5ad6b5ad608884,
        0xdef7bdef7bdef7ad, 0xad0f7bdef7bdef7b, 0x18c8320c6306d6b5, 0xf18def7bdef21083,
        0x6b43def7bde31bde, 0x64190631826b5ad, 0x8def7bdef211ef79, 0x5ad031bde31bde31,
        0x32108318c131ad6b, 0xef7bdef211ef7bde, 0xd6b43de318c631bd, 0x906420c6098c6b5a,
        0x7bdef211ef7bdef7, 0xb5ad031bde318c6f, 0x6420c6304c6322d6, 0xdef211ef7bdef18c,
        0xad6b40c631bdef7b, 0x78c83182631906b5, 0x4211ef7bdef18def, 0x6b5ad0f78c6f7bde,
        0xc6318c131908322d, 0x3def7bc6318def18, 0x5ad6b43def7bde42, 0xf78c6098c642106b,
        0xef7bdef18c6318de, 0xd6b5ad0f7bde423d, 0xbde304c6420c831a, 0x78c6318def18def7,
        0xb5ad6b43de423def, 0xef7826318c841906, 0xdef7bc6318def18d, 0x3def7bc2423def7b,
        0x98c1f7bc6f1bdef2, 0xffffffffffffffff, 0x8f7bdef1bfffffff, 0xe609bdef1bc6f7bc,
        0xffffffffffffffff, 0x23def7bc4fffffff, 0xf84c6f7bc6f1bdef, 0xffffffffffffffff,
        0x1ef7bdef0bffffff, 0x83fffcde378def79, 0xfffffffffffffff9, 0x47bdef7bc4ffffff,
        0x137fff378de37bde, 0xfffffffffffffffe, 0x3def7bdef0bfffff, 0xfffffffc631bdef2,
        0xfffffffffffffe60, 0x8f7bdef7bc4fffff, 0xdfffffff18c6f7bc, 0xffffffffffffff84,
        0x7bdef7bdef0bffff, 0xfffffffcde31bde4, 0xffffffffffff983f, 0x1ef7bdef7bc4ffff,
        0xffffffff378c6f79, 0xffffffffffffe137, 0xf7bc6f7bdef0bfff, 0xffffffffcc6f7bc8,
        0xffffffffffe60fff, 0x3def1bdef7bc4fff, 0xfffffffff31bdef2, 0xfffffffffff84dff,
        0xef78def7bdef0bff, 0xffffffffffc6f791, 0xffffffff3183ffff, 0x7bde37bdef7bc6ff,
        0xfffffffffff1bde4, 0xffffffffcc137fff, 0x1ef78def7bdef13f, 0xfffffffffffc6f79,
        0xfffffffff098dfff, 0xf78c6f1bdef7bc2f, 0xffffffffffff7bc8, 0xfffffff307ffffff,
        0x3de31bc6f7bdef13, 0xffffffffffffdef2, 0xfffffffc26ffffff, 0xef78c637bdef7bc2,
        0xfffffffffffff791, 0x3ffffcc1ffffffff, 0x7bde318def7bdef1, 0xfffffffffffffde4,
        0x2fffff09bfffffff, 0xde31bc6f7bdef7bc, 0xffffffffffffff23, 0x13ff307fffffffff,
        0xf78c6f1bdef7bdef, 0xffffffffffffffc8, 0xc2ffc26fffffffff, 0xbdef18de37bdef7b,
        0xffffffffffffff47, 0xf10c1fffffffffff, 0xef7bc6378def7bde, 0xffffffffffffffd1,
        0x9bffffffffff]),
    (words [0x0, 0xf8000000000000, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
        0x0, 0x0, 0x0, 0x0, 0x1c5000000000000, 0x0, 0x0, 0x18a800000000000, 0x0, 0x0,
        0x181c00000000000, 0x0, 0x0, 0x180b00000000000, 0x0, 0x0, 0x180301000000000, 0x0, 0x0,
        0x380040800000000, 0x0, 0x0, 0x300000d00000000, 0x0, 0x0, 0x300000380000000, 0x0, 0x0,
        0x300000340000000, 0x0, 0x0, 0x300000068000000])⟩

/-- The clauses of the refutation of the board 10_867. -/
def db10_867 : Bank ℕ :=
  (.fork (.fork (.fork (.fork (.fork (.leaf 0x12dc96c) (.leaf 0x203cf5f)) (.fork
      (.leaf 0x28e145c96d) (.leaf 0xa2e))) (.fork (.fork (.leaf 0x203ea2f) (.leaf 0x1028))
      (.leaf 0x40a203cf5f))) (.fork (.fork (.fork (.leaf 0x204301f) (.leaf 0xf5c))
      (.leaf 0x40a203cf5d)) (.fork (.fork (.leaf 0x2052a39) (.leaf 0xa39)) (.leaf 0x205101e))))
      (.fork (.fork (.fork (.fork (.leaf 0x1ebcf5c) (.leaf 0xf5f)) (.fork (.leaf 0x28e145c96f)
      (.leaf 0x0))) (.fork (.fork (.leaf 0x2042a2f) (.leaf 0x102b)) (.leaf 0x40aa040f5f))) (.fork
      (.fork (.fork (.leaf 0x2057029) (.leaf 0x101f)) (.leaf 0x40aa040f5d)) (.fork (.fork
      (.leaf 0x2056a39) (.leaf 0x1020)) (.leaf 0x1470a2e)))))

end RACatalog.S4N0.RA2997
