/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Theory.Bounded2963

/-!
# The board 6_15 of $2963_{3013}$

The board of the chart 15 of the far graphs on 6 vertices, and the clauses of its refutation
(`Solution.Theory.Bounded`): clause `i` is `clauseOf 1 (db6_15.read i)`.
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S4N0.RA2963

open Cslib.RelationAlgebra Bounded

/-- The board 6_15. -/
def board6_15 : Board :=
  ⟨30,
    (words [0x6842108410842101, 0xc6318c6318c6318c, 0xad6110820a0c6318, 0x7bdef7bdef7ad6b5,
        0x10448f7bdef7bdef, 0xef7bdeb5ad6b5884, 0xdef7bdef7bdef7bd, 0xad6b5ad620822223,
        0x7bdef7bdef7bdef7, 0xb584111088f7bdef, 0xef7bdef7bdeb5ad6, 0x84123def7bdef7bd,
        0xbdef7ad6b5ad6088, 0x7bdef7bdef7bdef7, 0x92102106d6b5ad0f, 0x41109ef7bdef2108,
        0x22b5ad6b43def088, 0xbde4211ef7912408, 0x5ad01109ef788417, 0xf7bde4224110ad6b,
        0x411082f7bc8423de, 0x420c908b5ad6b408, 0x90847bde11082210, 0x22d6b5ad0f7bdef7,
        0x213def1082104489, 0x6b43def2108f7bc2, 0x5ef782212112b5ad, 0x11ef7bdef1082210,
        0x89ef23def7bc642, 0xfffffffffff9041f, 0x8f7bdef1bfffffff, 0xfffffe208bc427bc,
        0xbc6fffffffffffff, 0x8444f105ef23def7, 0xffffffffffffffff, 0xe2791ef7bdef1bff,
        0xfffffff2083fffc5, 0xbdef7bc6ffffffff, 0xfc4117fff2789e47, 0xf1bfffffffffffff,
        0xfffc9e1791ef7bde, 0xffffffffffff0889, 0x3c8f7bdef7bc6fff, 0xffe4107fffffff11,
        0xf7bdef1bffffffff, 0x2fffffffc84f23de, 0xc6fffffffffff882, 0xfff20bc8f7bdef7b,
        0xfffffffe1113ffff, 0x47844f7bdef1bfff, 0x20ffffffffffffde, 0xdef7bc6fffffffc8,
        0xfffffffff791e213, 0x1bfffffff1045fff, 0xfffde47882f7bdef, 0xfffc2227ffffffff,
        0xc2f13def7bc6ffff, 0xffffffffffffff23, 0x7bdef1bfff9041ff, 0xffffffffc8f13c4f,
        0x6fffe208bfffffff, 0xfff23c4f0bdef7bc, 0x444fffffffffffff, 0x89ef7bdef1bfff8,
        0xffffffffffffd1ef, 0xef7bc62083ffffff, 0xfffffff47bc427bd, 0x84117fffffffffff,
        0xfd1ef105ef7bdef1, 0xffffffffffffffff, 0x889f]),
    (words [0x0, 0xf8000000, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
        0x1d8000000000, 0x0, 0xa000000000000000, 0x38, 0x0, 0x70300000, 0x0, 0xe000c000000000, 0x0,
        0x5000000000000000, 0x1c000, 0x0, 0x38000180000])⟩

/-- The clauses of the refutation of the board 6_15. -/
def db6_15 : Bank ℕ :=
  (.leaf 0x0)

end RACatalog.S4N0.RA2963
