/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Theory.Bounded2997

/-!
# The board 7_37 of $2997_{3013}$

The board of the chart 37 of the far graphs on 7 vertices, and the clauses of its refutation
(`Solution.Theory.Bounded`): clause `i` is `clauseOf 13 (db7_37.read i)`.
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S4N0.RA2997

open Cslib.RelationAlgebra Bounded

/-- The board 7_37. -/
def board7_37 : Board :=
  ⟨30,
    (words [0x842108410842101, 0x4430886110441105, 0xad6110820a082218, 0x7bdef7bdef5ad6b5,
        0x10448f7bdef7bdef, 0xef7bd6b5ad6b5884, 0xdef7bdef7bdef7bd, 0xad6b5ad620822223,
        0x7bdef7bdef7bdef5, 0xb584111088f7bdef, 0xef7bdef7bd6b5ad6, 0x84123def7bdef7bd,
        0xbdef5ad6b5ad6088, 0x7bdef7bdef7bdef7, 0x32106306d6b5ad0f, 0x6318c637bdef2108,
        0x26b5ad6b40c6f7bc, 0x8def211ef2106418, 0x5ad0318c637bde31, 0xf7bc8420c131ad6b,
        0x6318c631bdef211e, 0xc609908b5ad6b40c, 0xbde4211ef18c6318, 0x22d6b5ad0f7bdef7,
        0xf18def18c6304c83, 0x6b43def7bc8423de, 0xdef182632106b5ad, 0x90847bdef7bc6318,
        0x18c8422d6b5ad0f7, 0xf7bdef18c6318c13, 0x8f7bdef0908f7bde, 0xfffffe609bc637bc,
        0xbc4fffffffffffff, 0x84c6f18def23def7, 0xffffffffffffffff, 0xe3791ef7bdef0bff,
        0xffffffff983ff98d, 0xbdef7bc4ffffffff, 0xffe137fe6378de47, 0xf0bfffffffffffff,
        0xff98c6f23def7bde, 0xffffffffffe60fff, 0xbc8f7bdef7bc4fff, 0xfffff84dffffe631,
        0xf7bdef0bffffffff, 0xffffffffbde478c6, 0xc6ffffffffff3183, 0xffef791e31bdef7b,
        0xffffffcc137fffff, 0x478c6f7bdef13fff, 0xf098dffffffffbde, 0xdef7bc2fffffffff,
        0xfffffffef23c6f1b, 0x1bfffffe6307ffff, 0xffbc8f1bc6f7bdef, 0xff9826ffffffffff,
        0xc6f1bdef7bc4ffff, 0xbfffffffffffef23, 0x7bdef0bfffffe131, 0xfffffff91ef18def,
        0x6ffcc60fffffffff, 0xfe47bc637bdef7bc, 0x4dffffffffffffff, 0x18def7bdef13ff30,
        0xffffffffffff91ef, 0xef7bc2ffc2637fff, 0xfffffe8f7bc631bd, 0xc1fffffffffffff,
        0xa3def18c6f7bdef1, 0xffffffffffffffff, 0x9bff]),
    (words [0x0, 0xf8000000, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
        0x1d8000000000, 0x0, 0xa000000000000000, 0x19, 0x0, 0x18700000, 0x0, 0x3800c000000000, 0x0,
        0x5000000000000000, 0x7000, 0x0, 0xe000180000, 0x0, 0xc000070000000000])⟩

/-- A part of `db7_37`. -/
def db7_37_0 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0xea4750) (.leaf 0x9ef))
      (.leaf 0x58f631b11f)) (.fork (.leaf 0x2c6b633) (.leaf 0x8c23a853e08c4))) (.fork (.fork (.fork
      (.leaf 0x137c9bc) (.leaf 0xb46)) (.leaf 0x106282c3a5d3cc8ba)) (.fork (.leaf 0x3fe51e28bf)
      (.leaf 0x1aecd6c)))) (.fork (.fork (.fork (.fork (.leaf 0x117e8b9) (.leaf 0x118c))
      (.leaf 0x1f10f7475d)) (.fork (.leaf 0x163f) (.leaf 0x58d11127c5))) (.fork (.fork (.fork
      (.leaf 0x1d90ec6) (.leaf 0x1115)) (.leaf 0x1512a843afd1c47b6)) (.fork (.leaf 0x22329f5)
      (.leaf 0x8bf))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0xf767b7) (.leaf 0x1123))
      (.leaf 0x27d13d475d)) (.fork (.leaf 0x1113) (.leaf 0xb1a3b251d87c0))) (.fork (.fork (.fork
      (.leaf 0x13ea9f1) (.leaf 0x8e3)) (.leaf 0x118e8c23a853e08c4)) (.fork (.leaf 0x1aee9f5)
      (.leaf 0x45fa21cf767b4)))) (.fork (.fork (.fork (.fork (.leaf 0x11ce8e1) (.leaf 0x7ba))
      (.leaf 0x2d196789bf)) (.fork (.leaf 0x168e8f1) (.leaf 0x83141613cc8ba))) (.fork (.fork
      (.leaf 0x111a88c445a229112) (.leaf 0x163eb1a3b251d87c0)) (.fork (.leaf 0x58d60b2ff5)
      (.leaf 0xd77)))))) (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0xef4778) (.leaf 0x1119))
      (.leaf 0x232117c753)) (.fork (.leaf 0xff1) (.leaf 0xa883afd1c07b4))) (.fork (.fork (.fork
      (.leaf 0x13d69e7) (.leaf 0x8e6)) (.leaf 0x118e8c23a7d3e08c4)) (.fork (.leaf 0x44951e28c9)
      (.leaf 0x11908be)))) (.fork (.fork (.fork (.fork (.leaf 0x11928c3) (.leaf 0x11e08e6))
      (.leaf 0x23c11cc889)) (.fork (.leaf 0x168e7c5) (.leaf 0xb1e58c91d47be))) (.fork (.fork (.fork
      (.leaf 0xff87fb3fd1fe4ff0) (.leaf 0x1116)) (.leaf 0x163eb1a3b1d1d87c0)) (.fork
      (.leaf 0x22469f5) (.leaf 0x8c3))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0xf8a7c1)
      (.leaf 0x1184)) (.leaf 0x35d9ad877b)) (.fork (.leaf 0x118f) (.leaf 0x54411c07b4))) (.fork
      (.fork (.fork (.leaf 0x1d40e9e) (.leaf 0x1510)) (.leaf 0x1512a843af51c47b6)) (.fork
      (.leaf 0x1fda9eb) (.leaf 0x117e889)))) (.fork (.fork (.fork (.fork (.leaf 0x11e28eb)
      (.leaf 0x7b7)) (.leaf 0x106282c3a553cc8ba)) (.fork (.leaf 0x1aee8c9)
      (.leaf 0x20c30597fb22fd1127c5))) (.fork (.fork (.leaf 0x230b183) (.leaf 0x8303a5d3c88b8))
      (.fork (.leaf 0x542630b117) (.leaf 0x9eb))))))

/-- A part of `db7_37`. -/
def db7_37_1 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0xeb875a) (.leaf 0x9f1))
      (.leaf 0x232117c751)) (.fork (.leaf 0xfe9) (.leaf 0xa883af51c07b4))) (.fork (.fork (.fork
      (.leaf 0x13d69e5) (.leaf 0x8f1)) (.leaf 0x118c8c13a7d3dc8c2)) (.fork (.leaf 0x446d1ce8c9)
      (.leaf 0x22fd11275b)))) (.fork (.fork (.fork (.fork (.leaf 0x117e8bb) (.leaf 0x11e27c5))
      (.leaf 0x23c11cc887)) (.fork (.leaf 0x167a7bb) (.leaf 0xa8954211c47b6))) (.fork (.fork (.fork
      (.leaf 0xfee7f63fa9fd0fe6) (.leaf 0x1508)) (.leaf 0x163cb193b1d1d47be)) (.fork
      (.leaf 0x223a9f5) (.leaf 0x8c8))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0xf8a7bf)
      (.leaf 0x2319182)) (.leaf 0x35d9ad8779)) (.fork (.leaf 0x1121) (.leaf 0x168cb3c))) (.fork
      (.fork (.fork (.leaf 0x1d2ce94) (.leaf 0x111b)) (.leaf 0x1510a833af51c07b4)) (.fork
      (.leaf 0x1fce9eb) (.leaf 0x22fd10e7bb)))) (.fork (.fork (.fork (.fork (.leaf 0x11ce8e3)
      (.leaf 0x7b5)) (.leaf 0x106082b3a553c88b8)) (.fork (.leaf 0x1ada8bf)
      (.leaf 0x20b2ff67f922fd1127c5))) (.fork (.fork (.leaf 0x1124891448223d11c)
      (.leaf 0x8303a553c88b8)) (.fork (.leaf 0x58f60c2ff3) (.leaf 0xd6c)))))) (.fork (.fork (.fork
      (.fork (.fork (.fork (.leaf 0xf767b5) (.leaf 0x111d)) (.leaf 0x27d13d475b)) (.fork
      (.leaf 0x1057) (.leaf 0xb1a3b1d1d87c0))) (.fork (.fork (.fork (.leaf 0x13ea9ef)
      (.leaf 0x8e1)) (.leaf 0x118c8c13a853dc8c2)) (.fork (.leaf 0x1ada9eb) (.leaf 0x13e89ea))))
      (.fork (.fork (.fork (.fork (.leaf 0x11928c5) (.leaf 0x7c5)) (.leaf 0x2d196789bd)) (.fork
      (.leaf 0x167a8e7) (.leaf 0x41813c88b8))) (.fork (.fork (.fork (.leaf 0x20c7061) (.leaf 0x0))
      (.leaf 0x163cb193b251d47be)) (.fork (.leaf 0x54260b2feb) (.leaf 0x8c5))))) (.fork (.fork
      (.fork (.fork (.fork (.leaf 0x1110886) (.leaf 0x1183)) (.leaf 0x1f10f7475b)) (.fork
      (.leaf 0x1507) (.leaf 0x58d11d87c0))) (.fork (.fork (.fork (.leaf 0x1d7cebc) (.leaf 0x1513))
      (.leaf 0x1510a833afd1c07b4)) (.fork (.leaf 0x1fee9eb) (.leaf 0xf887ba)))) (.fork (.fork
      (.fork (.fork (.leaf 0x11e28ed) (.leaf 0xb3d)) (.leaf 0x106082b3a5d3c88b8)) (.fork
      (.leaf 0x3fbd1ce8bf) (.leaf 0x10594f5a2fd11275b))) (.fork (.fork (.leaf 0x2a27511)
      (.leaf 0x8c23a7d3e08c4)) (.fork (.leaf 0x544631b115) (.leaf 0x9f4))))))

/-- A part of `db7_37`. -/
def db7_37_2 : Bank ℕ :=
  .fork db7_37_0 db7_37_1

/-- The clauses of the refutation of the board 7_37. -/
def db7_37 : Bank ℕ :=
  db7_37_2

end RACatalog.S4N0.RA2997
