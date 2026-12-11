/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Theory.Bounded2997

/-!
# The board 6_16 of $2997_{3013}$

The board of the chart 16 of the far graphs on 6 vertices, and the clauses of its refutation
(`Solution.Theory.Bounded`): clause `i` is `clauseOf 12 (db6_16.read i)`.
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S4N0.RA2997

open Cslib.RelationAlgebra Bounded

/-- The board 6_16. -/
def board6_16 : Board :=
  ⟨28,
    (words [0x2842108410842101, 0x86110c2218443088, 0xad6b584420828208, 0x7bdef7bdef7bdeb5,
        0xb588410448f7bdef, 0xef7bdef7bdeb5ad6, 0x8208888f7bdef7bd, 0xbdef7bdeb5ad6b58,
        0x1088f7bdef7bdef7, 0xf7bdeb5ad6b58411, 0x8f7bdef7bdef7bde, 0xdeb5ad6b58222104,
        0xbdef7bdef7bdef7b, 0x2106306d6b5ad0f7, 0x318c6f7bdef79084, 0x609ad6b5ad0318c6,
        0xc6f7bc8423de4190, 0xad6b5ad031bdef18, 0x211ef7bde420c131, 0xb5ad0318c637bde4,
        0x6318c631826422d6, 0xd0f7bdef2108f7bc, 0x8c6304c8322d6b5a, 0x790847bde318def7,
        0x98c8422d6b5ad0f, 0xef7bde318c6318c6, 0xdef23def7bc2423d, 0xffffffffffcc1318,
        0x23def7bc4fffffff, 0xfffffffc26318def, 0xef7bc2ffffffffff, 0xe6307ff378de47bd,
        0xbc6fffffffffffff, 0x9bff378de47bdef7, 0xfffffffffffffe60, 0xf378de47bdef7bc4,
        0xffffffffffe131bf, 0xbc8f7bdef7bc2fff, 0xffff3183ffffff31, 0xf7bdef7bc6ffffff,
        0xf304dffffff31bc8, 0xdef7bc4fffffffff, 0x8dffffff31bc8f7b, 0x7bc2ffffffffff09,
        0xffffff791e31bdef, 0x6ffffff98c1fffff, 0xfff791e31bdef7bc, 0xffff9826ffffffff,
        0x791e31bdef7bc4ff, 0xf84c6fffffffffff, 0x6f1bdef7bc2fffff, 0xfffffffffffff23c,
        0xbdef7bc6ffcc60ff, 0xffffffffff23c6f1, 0xf7bc4ffcc137ffff, 0xfffffff23c6f1bde,
        0xc2ffc2637fffffff, 0xfff47bc631bdef7b, 0x7ffffffffffffff, 0x47bc631bdef7bc43,
        0xffffffffffffffff, 0x9bf]),
    (words [0x0, 0x3e00000, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
        0x3e000000000, 0x0, 0x1ca000000000000, 0x0, 0xc000000000000000, 0xe0, 0x0, 0x7000c0, 0x0,
        0x3800140000, 0x0, 0xc0001c0000000])⟩

/-- The clauses of the refutation of the board 6_16. -/
def db6_16 : Bank ℕ :=
  (.fork (.fork (.fork (.fork (.fork (.leaf 0xd60d4) (.leaf 0xcecbd49a4)) (.fork (.leaf 0xcd998f)
      (.leaf 0x0))) (.fork (.fork (.leaf 0x9a59a3) (.leaf 0x9a2998)) (.leaf 0x9a299898e91f)))
      (.fork (.fork (.fork (.leaf 0x99198f) (.leaf 0xbd49a3)) (.leaf 0xced9a3)) (.fork (.fork
      (.leaf 0xbcb999) (.leaf 0x9a2)) (.leaf 0xce2bca99a0d5)))) (.fork (.fork (.fork (.fork
      (.leaf 0x91e91c) (.leaf 0xbca9990d5)) (.leaf 0xce3999)) (.fork (.fork (.leaf 0xbc198f)
      (.leaf 0x999)) (.leaf 0xcd8bc0990))) (.fork (.fork (.fork (.leaf 0x99b999) (.leaf 0x98f))
      (.leaf 0x9a299898e91d)) (.fork (.fork (.leaf 0xbd59a3) (.leaf 0xbd5))
      (.leaf 0xce2bca99a0d7)))))

end RACatalog.S4N0.RA2997
