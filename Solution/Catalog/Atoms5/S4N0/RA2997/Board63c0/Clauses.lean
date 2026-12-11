/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Theory.Bounded2997

/-!
# The board 63c0 of $2997_{3013}$

The board of the chart 3 of the far graphs on 6 vertices, and the clauses of its refutation
(`Solution.Theory.Bounded`): clause `i` is `clauseOf 1 (db63c0.read i)`.
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S4N0.RA2997

open Cslib.RelationAlgebra Bounded

/-- The board 63c0. -/
def board63c0 : Board :=
  ⟨28,
    (words [0x2842108410842101, 0x8221084210841084, 0xad6b584420828208, 0x7bdef7bdef7bdeb5,
        0xb588410448f7bdef, 0xef7bdef7bdeb5ad6, 0x8208888f7bdef7bd, 0xbdef7bdeb5ad6b58,
        0x1088f7bdef7bdef7, 0xf7bdeb5ad6b58411, 0x8f7bdef7bdef7bde, 0xdeb5ad6b58222104,
        0xbdef7bdef7bdef7b, 0x20c6306d6b5ad0f7, 0xf7bdef7908b59083, 0x609ad6b5ad0f78c6,
        0xde423de422d6320c, 0xad6b5ad0f78c6f7b, 0x7bdeb22c8418c131, 0xb5ad031bdef7908f,
        0xe459164182631ad6, 0xd031bde423def7bd, 0x8c6404c6422d6b5a, 0x1908f7bde318c631,
        0xa10831ad6b5ad03, 0x6318c6f7bde318c6, 0xc8b23def7bc2420c, 0x8c6f78c6f18c131a,
        0x23def7bc2f7bdef7, 0xf78c63782631916b, 0xef7bc2f7bde31bde, 0xde307c631ac845bd,
        0xbc2f7bdef78c631b, 0x98de3191645bdef7, 0xf7bde31bde31bde0, 0x6f1bdef23def7bc4,
        0xfefffffffcc1f78c, 0xbdef23def7bc4ffb, 0xffffffc26f78c6f1, 0x47bdef7bc4ffbfef,
        0xf307ff31bdef1bde, 0xdef7bc4ffbfeffff, 0xbff31bdef1bde47b, 0x7bc4ffbfefffff09,
        0xf1bc637bc8f7bdef, 0x4ffbfeffcc1fffff, 0xc637bc8f7bdef7bc, 0xbfeffc26ffffff1b,
        0x791ef7bdef7bc4ff, 0x307fffffff378de3, 0xef7bdef7bc4ffbfe, 0xfffffff378de3791,
        0xbdef7bc2ffbfe09b, 0x7bdef7bde323de31, 0xf7bc4f7cc1f7bdef, 0xff7bde323de31bde,
        0xc2ff826fffffffff, 0xbde418c6f7bdef7b, 0x7dff7bdef7bdef7, 0x418c6f7bdef7bc43,
        0xefffffffffff7bde, 0x9bf]),
    (words [0x0, 0x3e00000, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
        0x334000000000, 0x0, 0xcc4000000000000, 0x0, 0x8000000000000000, 0x305, 0x0, 0xc0a800, 0x0,
        0x30008c0000, 0x0, 0xc000700000000])⟩

/-- The clauses of the refutation of the board 63c0. -/
def db63c0 : Bank ℕ :=
  (.leaf 0x0)

end RACatalog.S4N0.RA2997
