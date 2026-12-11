/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Theory.Bounded2997

/-!
# The board 8_52 of $2997_{3013}$

The board of the chart 52 of the far graphs on 8 vertices, and the clauses of its refutation
(`Solution.Theory.Bounded`): clause `i` is `clauseOf 14 (db8_52.read i)`.
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S4N0.RA2997

open Cslib.RelationAlgebra Bounded

/-- The board 8_52. -/
def board8_52 : Board :=
  ⟨38,
    (words [0x842108410842101, 0xc6110c6110c220a1, 0x8220886110c6110, 0x5ad6b5ad6110820a,
        0xf7bdef7bdef7bdeb, 0x8f7bdef7bdef7bde, 0xd6b5ad6b58841044, 0xbdef7bdef7bdef7a,
        0x23def7bdef7bdef7, 0xb5ad6b5ad6208222, 0xef7bdef7bdef7bde, 0x88f7bdef7bdef7bd,
        0xad6b5ad6b5841110, 0x7bdef7bdef7bdef7, 0x123def7bdef7bdef, 0xeb5ad6b5ad608884,
        0xdef7bdef7bdef7bd, 0xad0f7bdef7bdef7b, 0x2106420c6306d6b5, 0x37bdef7bdef7bde4,
        0x6b40c6f78c6318c6, 0xde4190631826b5ad, 0xbdef7bdef7bc8423, 0x5ad031bde318def7,
        0xf78c8318c131ad6b, 0xef7bdef210847bde, 0xd6b43de31bdef7bd, 0xbde320c6098c6b5a,
        0x7bc84211ef7bdef7, 0xb5ad0f78c6f7bdef, 0xe318c6304c6322d6, 0x847bdef7bdef7bd,
        0xad6b43def7bdef21, 0x18c63182631908b5, 0xf7bdef7bdef7bc63, 0x6b5ad0f7bde4211e,
        0xdef79013190831ad, 0xbdef18c6318c637b, 0x5ad6b40c6423def7, 0x318c60a0c631908b,
        0xef7bdef7bdef7bc6, 0xdef7bc2420c6f7bd, 0xfff304de31bdef23, 0xffffffffffffffff,
        0xf7bdef13ffffffff, 0xfffc26378c6f7bc8, 0xffffffffffffffff, 0xbdef7bc2ffffffff,
        0x98c1ffcde37bde47, 0xffffffffffffffff, 0xef7bdef1bfffffff, 0xe609bff378def791,
        0xffffffffffffffff, 0x7bdef7bc4fffffff, 0xf84c6ffcde37bde4, 0xffffffffffffffff,
        0xdef7bdef0bffffff, 0x83fffffff1bdef23, 0xffffffffffffe631, 0xf7bdef7bc6ffffff,
        0x137ffffffc6f7bc8, 0xfffffffffffff98c, 0x3def7bdef1bfffff, 0x98dfffffff1bdef2,
        0xfffffffffffffe60, 0x8f7bdef7bc4fffff, 0xc637ffffffc6f7bc, 0xffffffffffffff84,
        0x7bdef7bdef0bffff, 0xfffffffffff1bde4, 0xfffffffffe63183f, 0x1ef7bdef7bc6ffff,
        0xfffffffffffc6f79, 0xffffffffff98c137, 0x47bdef7bdef1bfff, 0xffffffffffff1bde,
        0xffffffffffe6098d, 0x91ef7bdef7bc4fff, 0x7fffffffffffc6f7, 0xfffffffffff84c63,
        0x8f7bc6f7bdef0bff, 0xfffffffffffff7bc, 0xffffffe63183ffff, 0x23def1bdef7bc6ff,
        0xfffffffffffffdef, 0xfffffff98c137fff, 0xc8f7bc6f7bdef1bf, 0xffffffffffffff7b,
        0xfffffffe6098dfff, 0xf23def1bdef7bc4f, 0xffffffffffffffde, 0xffffffff84c637ff,
        0x91ef78c6f7bdef0b, 0xfffffffffffffff7, 0xfffff3183fffffff, 0xe47bde31bdef7bc6,
        0xfffffffffffffffd, 0x3ffffcc137ffffff, 0x791ef78c6f7bdef1, 0xffffffffffffffff,
        0x2fffff098dffffff, 0xc8f78c6f7bdef7bc, 0xfffffffffffffffc, 0x13ff307fffffffff,
        0x323de31bdef7bdef, 0xffffffffffffffff, 0xc2ffc26fffffffff, 0xd06f7bde31bdef7b,
        0xffffffffffffffff, 0xf10c1fffffffffff, 0xf41bdef78c6f7bde, 0xffffffffffffffff,
        0x9bffffffffff]),
    (words [0x0, 0xf8000000000000, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
        0x0, 0x0, 0x0, 0x0, 0x3b000000000000, 0x0, 0x0, 0x72800000000000, 0x0, 0x0,
        0x1e0400000000000, 0x0, 0x0, 0x780100000000000, 0x0, 0x0, 0x1e00001000000000, 0x0, 0x0,
        0x3800000c00000000, 0x0, 0x0, 0x3000008c00000000, 0x0, 0x0, 0x30000010c0000000])⟩

/-- A part of `db8_52`. -/
def db8_52_0 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x510142) (.leaf 0x149e525148a))
      (.leaf 0xbda51bb)) (.fork (.fork (.leaf 0x1627) (.leaf 0x58bd1b9)) (.leaf 0x2bf8af42b30931)))
      (.fork (.fork (.fork (.leaf 0x43410ce) (.leaf 0x13152ea4a2d)) (.leaf 0x2f7358dd605)) (.fork
      (.fork (.leaf 0x17b92f64afd) (.leaf 0x102a)) (.leaf 0xbd9af5c521930f3a58d1a)))) (.fork (.fork
      (.fork (.fork (.leaf 0x34ccd2f) (.leaf 0xbd2549f52614844c5cea2)) (.leaf 0xc37d315)) (.fork
      (.fork (.leaf 0x5edca5d) (.leaf 0xcf6ef585245485)) (.leaf 0x4c893184c390d1))) (.fork (.fork
      (.fork (.leaf 0x162e58b162a58a1626) (.leaf 0x1788585d607527948a4c8930e46e502a3ab0e9a34c0d1e))
      (.leaf 0x32535e7578f)) (.fork (.leaf 0x104f3b4cdc5) (.leaf 0x585160a438caf2))))) (.fork
      (.fork (.fork (.fork (.fork (.leaf 0x2f04bbb) (.leaf 0x16344f752652bd0af2))
      (.leaf 0x522530d)) (.fork (.fork (.leaf 0xba928b4933) (.leaf 0x17a9))
      (.leaf 0x1796586949e40a8a37))) (.fork (.fork (.fork (.leaf 0x4cf133a) (.leaf 0x525548b))
      (.leaf 0x33db58ad621)) (.fork (.fork (.leaf 0x4c84d31) (.leaf 0xaf8))
      (.leaf 0x163c58c93db4978af2)))) (.fork (.fork (.fork (.fork (.leaf 0x3abcead)
      (.leaf 0xbd7549052393184c58ea03a78d243488143)) (.leaf 0x30e352bd491)) (.fork (.fork
      (.leaf 0xdc32b2cac1) (.leaf 0xbd657ab)) (.leaf 0xbc42ee8ae12b00ab6))) (.fork (.fork (.fork
      (.leaf 0xbdaef67) (.leaf 0x11b9413ced63b50ed22f10acb)) (.leaf 0x325dbd96f51)) (.fork
      (.leaf 0x1787406cf71) (.leaf 0x46e11ae)))))) (.fork (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x2ae0ab6) (.leaf 0x3252c36177e588561752191b14080a21)) (.leaf 0xc39d1b9)) (.fork
      (.fork (.leaf 0xc38c145) (.leaf 0x30dd)) (.leaf 0x177e58094864048a21))) (.fork (.fork (.fork
      (.leaf 0x473d1cb) (.leaf 0x413ced33b18de12b2c944)) (.leaf 0x30e358ad60d)) (.fork (.fork
      (.leaf 0x325d2f14bb1) (.leaf 0x177d)) (.leaf 0x325ac941321)))) (.fork (.fork (.fork (.fork
      (.leaf 0x37ecdf9) (.leaf 0xbd9577d58514844094a21)) (.leaf 0x2f47523d485)) (.fork (.fork
      (.leaf 0x30df292ca2b) (.leaf 0x1603)) (.leaf 0x17905e1977c43bcafc))) (.fork (.fork (.fork
      (.leaf 0x5e5d791) (.leaf 0x2f5d585960c46e4af9)) (.leaf 0x35675ef57ab)) (.fork
      (.leaf 0x14af3afcde3) (.leaf 0x3254526931d3aa8d2e))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x31f4c7b) (.leaf 0xc96d48f522d484)) (.leaf 0x178d4c6526f)) (.fork (.fork
      (.leaf 0x46e4a4d) (.leaf 0xbd2549f5211317)) (.leaf 0x34c8d283478c51))) (.fork (.fork (.fork
      (.leaf 0x527d49b) (.leaf 0x5e097805df977c)) (.leaf 0x30d55e85787)) (.fork
      (.leaf 0x17813474c7f) (.leaf 0x3568d5794ad2f10a48)))) (.fork (.fork (.fork (.fork
      (.leaf 0x408501b) (.leaf 0x5e5978c5e08b02)) (.leaf 0x33db52bd4a5)) (.fork (.fork
      (.leaf 0x16032e7caf5) (.leaf 0x1316)) (.leaf 0x58a96204f7126537b0c70))) (.fork (.fork (.fork
      (.leaf 0x3262c98325ec97325a) (.leaf 0x17bc46e4df92f14af5)) (.leaf 0x33dbc39f0d5)) (.fork
      (.leaf 0x30fb414d021) (.leaf 0x2f28bc0))))))

/-- A part of `db8_52`. -/
def db8_52_1 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x2910a422900a3e) (.leaf 0x177c5211010))
      (.leaf 0xc36d1af)) (.fork (.fork (.leaf 0xbd1c143) (.leaf 0x11b1)) (.leaf 0xc7e31d093d)))
      (.fork (.fork (.fork (.leaf 0x46e91b846d91b4)
      (.leaf 0x326ac99b255bdb2f5d5e7161b58195fe52911b9)) (.leaf 0x30d5588d611)) (.fork (.fork
      (.leaf 0x30cf2eccba9) (.leaf 0x2f52)) (.leaf 0xc3830d652393193a78d22)))) (.fork (.fork (.fork
      (.fork (.leaf 0x3710dc2) (.leaf 0xbd4d4844c88ea3)) (.leaf 0xc96d31d)) (.fork (.fork
      (.leaf 0x2f592914a21) (.leaf 0x33dbc38b0d5)) (.leaf 0x16165831602438caf4))) (.fork (.fork
      (.fork (.leaf 0x5dfd77d) (.leaf 0x581d49452291b9)) (.leaf 0x32635ead797)) (.fork
      (.leaf 0x4c5cea5) (.leaf 0x5871263))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x30f8c3c)
      (.leaf 0x325a585549e52111bb40a90244040a21)) (.leaf 0x160f4c5d265)) (.fork (.fork
      (.leaf 0xebd2924945) (.leaf 0x1039)) (.leaf 0x5e9962a52b91b640e8a4f))) (.fork (.fork (.fork
      (.leaf 0x522d487) (.leaf 0x32545e21607524148a4c8930e46e502a3ab0d30)) (.leaf 0x2f595e6d77f))
      (.fork (.leaf 0x161934c4c73) (.leaf 0xbdeaf70521530a2e78a22)))) (.fork (.fork (.fork (.fork
      (.leaf 0x3d28f48) (.leaf 0x2f66bd9148a)) (.leaf 0x3253528d499)) (.fork (.fork
      (.leaf 0xf532b7cacb) (.leaf 0xbd6579640acaca)) (.leaf 0x11ba46c10cf))) (.fork (.fork (.fork
      (.leaf 0x30e6c3930e2c3830de) (.leaf 0xc37d62b5818af5)) (.leaf 0x3567bdf6f67)) (.fork
      (.leaf 0x30d540cd01b) (.leaf 0x30eb5e2149546f90424084a53)))))) (.fork (.fork (.fork (.fork
      (.fork (.fork (.leaf 0x2bfcafd) (.leaf 0x33d9c96b2535ea17a25e6d797)) (.leaf 0xc96d1bb))
      (.fork (.fork (.leaf 0x356b) (.leaf 0x30df)) (.leaf 0x1786582948e4068a2d))) (.fork (.fork
      (.fork (.leaf 0x4c3930c4c29308) (.leaf 0xbd7148b4c8cea23a58d26)) (.leaf 0x325b58bd615))
      (.fork (.fork (.leaf 0x4994c73) (.leaf 0x14ad)) (.leaf 0xd5a3540c67)))) (.fork (.fork (.fork
      (.fork (.leaf 0x3a94e9f) (.leaf 0xc96977e521902a2914a21)) (.leaf 0x30cd526548f)) (.fork
      (.fork (.leaf 0xc3f2b0cab9) (.leaf 0xbbc2b08ab8)) (.leaf 0xc97b0e2bd991bb2f18a4a))) (.fork
      (.fork (.fork (.leaf 0xbd4af50) (.leaf 0xbd7560c526d498525549046e5017))
      (.leaf 0x30dbbd66f49)) (.fork (.leaf 0x17973abcdfb) (.leaf 0x58f13db4978af2))))) (.fork
      (.fork (.fork (.fork (.fork (.leaf 0x349cd23) (.leaf 0x3254527d3223aa8d2e))
      (.leaf 0xbd7d30f)) (.fork (.fork (.leaf 0x58c4a53)
      (.leaf 0xcf6f26ec976f58bd4d7ab5e5962b523ceaf37bcd3331ccaca)) (.leaf 0x102640710123d24acc)))
      (.fork (.fork (.fork (.leaf 0x583560b) (.leaf 0xc963256c953252)) (.leaf 0x30df5ead787))
      (.fork (.leaf 0x17bf356cc7f) (.leaf 0x585949a4098a37)))) (.fork (.fork (.fork (.fork
      (.leaf 0x40d5033) (.leaf 0xcf96f5d58e560658154854c893202ecca22)) (.leaf 0x2f595895605))
      (.fork (.fork (.leaf 0x16352f44af5) (.leaf 0x2f64)) (.leaf 0xbd92f5a52113093a50d18))) (.fork
      (.fork (.fork (.leaf 0xd59755f) (.leaf 0xc3797ab5e8926546e4afe2bf0af8))
      (.leaf 0x33d9c977253)) (.fork (.leaf 0x356d414d03d) (.leaf 0xd303498d1c))))))

/-- A part of `db8_52`. -/
def db8_52_2 : Bank ℕ :=
  .fork db8_52_0 db8_52_1

/-- A part of `db8_52`. -/
def db8_52_3 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x2590962) (.leaf 0xc3754944c311b9))
      (.leaf 0xbdf51cf)) (.fork (.fork (.leaf 0x1793) (.leaf 0x58451b9)) (.leaf 0xb022be0933)))
      (.fork (.fork (.fork (.leaf 0x46c11ae46b11aa) (.leaf 0x3b58ecc)) (.leaf 0x30cd585560b))
      (.fork (.fork (.leaf 0x2f532eccb9f) (.leaf 0x149a)) (.leaf 0xc3830d652393153a78d22)))) (.fork
      (.fork (.fork (.fork (.leaf 0x3544d4b) (.leaf 0x17915df5614527d4844c8ca21))
      (.leaf 0xc395319)) (.fork (.fork (.leaf 0x2f5128d4a21) (.leaf 0x58ad606))
      (.leaf 0x526148e52110db))) (.fork (.fork (.fork (.leaf 0x163858d963458c9630)
      (.leaf 0x5e1d60b580949446e4a21)) (.leaf 0x325b5ead795)) (.fork (.leaf 0x4c34e99)
      (.leaf 0x30d4bd611af))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x2f2cbc5) (.leaf
      (words [0x262f2cacc293ca21, 0x131846d91b43a88d, 0xdf5615580d49e4c8, 0x6bdaaf68bd757975,
      0x325dc96325]))) (.leaf 0x5255317)) (.fork (.fork (.leaf 0xc3d251493b) (.leaf 0x1032))
      (.leaf 0x5e9162852b11b440e0a4b))) (.fork (.fork (.fork (.leaf 0x4f993e4)
      (.leaf 0x5e1960746e4a21)) (.leaf 0x356958f5629)) (.fork (.leaf 0x14ad3504c65)
      (.leaf 0x17b85eb93e549a0afc)))) (.fork (.fork (.fork (.fork (.leaf 0x3b34ec7)
      (.leaf 0x2f6abd9af53527d4854c30e96)) (.leaf 0xc3bd495)) (.fork (.fork (.leaf 0xec72f3cac1)
      (.leaf 0x2f595829021)) (.leaf 0x103e40d0f53))) (.fork (.fork (.fork
      (.leaf 0x30dcc36b0d8c35b0d4) (.leaf 0x58f96344980af4)) (.leaf 0x33dbbdaef59)) (.fork
      (.leaf 0x2f5940cd017) (.leaf 0x40f1032)))))) (.fork (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x2b80ade) (.leaf 0x177e52791b1409ca21)) (.leaf 0xc95d1b1)) (.fork (.fork
      (.leaf 0x325f) (.leaf 0xa4e)) (.leaf 0x1782581948a4058a23))) (.fork (.fork (.fork
      (.leaf 0x49b926c49a9268) (.leaf 0x30e12f14a49)) (.leaf 0x32555885617)) (.fork (.fork
      (.leaf 0xe9f348cc3d) (.leaf 0x162b)) (.leaf 0x355ecf8933d3b18d4a)))) (.fork (.fork (.fork
      (.fork (.leaf 0x3a6ce97) (.leaf 0xbd914844c5d30c)) (.leaf 0x2f59528d48b)) (.fork (.fork
      (.leaf 0x30eb294ca2b) (.leaf 0x30e75ead782527d016)) (.leaf 0xc94b0d6bd691b12ee8a3e))) (.fork
      (.fork (.fork (.leaf 0x5ec57af) (.leaf 0x30e2c3614904c613163a80d24)) (.leaf 0x30d5bd76f47))
      (.fork (.leaf 0x16373b2cdef) (.leaf 0xd57933b3b18d4a))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x3474d1b) (.leaf 0x325abd96f495e91615523d31740ad0244040a21)) (.leaf 0x17974c8d26f))
      (.fork (.fork (.leaf 0x57fca23) (.leaf 0x409901c4048acc)) (.leaf 0x3ab8ea43a68dcd))) (.fork
      (.fork (.fork (.leaf 0x52bd4ad) (.leaf 0x5ef97bc5ee17b6)) (.leaf 0x30d55e85789)) (.fork
      (.leaf 0x179734c4c7d) (.leaf 0x356ed5914af2f28a4e)))) (.fork (.fork (.fork (.fork
      (.leaf 0x40ad025) (.leaf 0xbdc2f6c58dd605)) (.leaf 0x2f5358555ff)) (.fork (.fork
      (.leaf 0x16252f04af9) (.leaf 0x1495)) (.leaf 0x17a85e7926b37e0c7c))) (.fork (.fork (.fork
      (.leaf 0xcf6b3d8) (.leaf 0xc37d7ab49951b92f14afe2be0af3)) (.leaf 0x33efc3d70d5)) (.fork
      (.leaf 0x325b40f5027) (.leaf 0x17885df8afe))))))

/-- A part of `db8_52`. -/
def db8_52_4 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x293ca49) (.leaf 0x177d5851499521ca21))
      (.leaf 0xc37d1b7)) (.fork (.fork (.leaf 0xc33c145) (.leaf 0xbc1)) (.leaf 0xdfa37c0947)))
      (.fork (.fork (.fork (.leaf 0x46ed1b7) (.leaf 0x2f1ca492514931)) (.leaf 0x30df58bd60b))
      (.fork (.fork (.leaf 0x32532eecbb1) (.leaf 0xa20)) (.leaf 0xc98b258527931d3ab8d32)))) (.fork
      (.fork (.fork (.fork (.leaf 0x37c4ded) (.leaf 0x5df561452794844c34a21))
      (.leaf 0x161552653db)) (.fork (.fork (.leaf 0x30cd28d4a2b) (.leaf 0x162e5819486))
      (.leaf 0x161a58416064394af8))) (.fork (.fork (.fork (.leaf 0x5e25787)
      (.leaf 0xc962f5d585d499521d1b9)) (.leaf 0x33d95e9579b)) (.fork (.leaf 0x4c8cead)
      (.leaf 0x2f6452113093a50d18))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x31d4c6f)
      (.leaf 0x5ee126f2bf8afc)) (.leaf 0x588d265)) (.fork (.fork (.leaf 0x40f4a4d)
      (.leaf 0x33d9bd9d486)) (.leaf 0x17b058d11c04110a55))) (.fork (.fork (.fork (.leaf 0x5255491)
      (.leaf 0x581960458095fe)) (.leaf 0x2f7d5edd77f)) (.fork (.leaf 0x16373544c73)
      (.leaf 0x33eccf894a32ee8a3e)))) (.fork (.fork (.fork (.fork (.leaf 0x404d011)
      (.leaf 0x3262c96149e4c893203ab8d32)) (.leaf 0x325b52bd49f)) (.fork (.fork (.leaf 0x46e4bcb)
      (.leaf 0x2f59)) (.leaf 0x162e589125f37c0c74))) (.fork (.fork (.fork
      (.leaf 0x3258c95b254c94b250) (.leaf 0x17aa5e80df9)) (.leaf 0x325dc3870cd)) (.fork
      (.leaf 0x30df40f501b) (.leaf 0x17ae46f9042)))))) (.fork (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x2ea0ba6) (.leaf 0x14985239484)) (.leaf 0xc9ad1c5)) (.fork (.fork
      (.leaf 0xac3251c933) (.leaf 0xa4b)) (.leaf 0x1792585949a4098a35))) (.fork (.fork (.fork
      (.leaf 0x4c65313) (.leaf 0x527d48b)) (.leaf 0x325b58ad61b)) (.fork (.fork (.leaf 0x4c3cd1d)
      (.leaf 0xafc)) (.leaf 0x10524120f5d)))) (.fork (.fork (.fork (.fork (.leaf 0x3ab4ea9)
      (.leaf 0x3254527d30f3a88d26)) (.leaf 0x30d95295491)) (.fork (.fork (.leaf 0xd4b2f3cab7)
      (.leaf 0x2f595ead634585549e)) (.leaf 0xa4e2910965))) (.fork (.fork (.fork (.leaf 0xbd86f5d)
      (.leaf 0xbd75498521d1b9)) (.leaf 0x30e3bd9ef49)) (.fork (.leaf 0x32773b5ceaf)
      (.leaf 0xcfb14a32ee8a3e))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x34a4d27)
      (.leaf 0x325dc9570e6c3930de58b962c585560d52413193a80d24)) (.leaf 0xc36d317)) (.fork (.fork
      (.leaf 0x5e3ca37) (.leaf 0x3568)) (.leaf 0x40a90204058f4b))) (.fork (.fork (.fork
      (.leaf 0x585d615) (.leaf 0xd5bb56cd5a3566)) (.leaf 0x30e75ead78d)) (.fork
      (.leaf 0x30fb356cd29) (.leaf 0x5eb91be4108a53)))) (.fork (.fork (.fork (.fork
      (.leaf 0x40fd03b) (.leaf 0x2f6abd7548a3a64d30)) (.leaf 0x2f59588d607)) (.fork (.fork
      (.leaf 0x17a12f04b03) (.leaf 0x30e2)) (.leaf 0xbd9af5c521930b3a58d1a))) (.fork (.fork (.fork
      (.leaf 0x5824145) (.leaf 0xc96d7ab58bd03d)) (.leaf 0x3569c9c725d)) (.fork (.leaf 0xbd7d1af)
      (.leaf 0x5e417865df0afc))))))

/-- A part of `db8_52`. -/
def db8_52_5 : Bank ℕ :=
  .fork db8_52_3 db8_52_4

/-- A part of `db8_52`. -/
def db8_52_6 : Bank ℕ :=
  .fork db8_52_2 db8_52_5

/-- A part of `db8_52`. -/
def db8_52_7 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x24f093a) (.leaf 0xc96f0dd52511b9))
      (.leaf 0xbdb51c5)) (.fork (.fork (.leaf 0x177b) (.leaf 0x162546e4af2))
      (.leaf 0x2bf0af22b28933))) (.fork (.fork (.fork (.leaf 0x43910e2) (.leaf 0x37e0dee))
      (.leaf 0x2f7558dd605)) (.fork (.fork (.leaf 0x2f492ea4b9f) (.leaf 0x1025))
      (.leaf 0xc38b0d852413133a80d24)))) (.fork (.fork (.fork (.fork (.leaf 0x3508d40)
      (.leaf 0x161552110244040a21)) (.leaf 0xc39d317)) (.fork (.fork (.leaf 0x2f4728aca21)
      (.leaf 0x33dbbd61485)) (.leaf 0x526949052190d9))) (.fork (.fork (.fork (.leaf 0x58bd629)
      (.leaf 0x160a581d1b940a8a21)) (.leaf 0x325b5ead791)) (.fork (.leaf 0x49b4df9)
      (.leaf 0x5e2177e43b4afe))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x2f28bc82f18bc4)
      (.leaf 0x13224c6130e)) (.leaf 0x522d30d)) (.fork (.fork (.leaf 0xbc52924931) (.leaf 0xbc7))
      (.leaf 0x5e6961e52891aa40b8a45))) (.fork (.fork (.fork (.leaf 0x4f713da)
      (.leaf 0xc94f0cd5e7160b580949e52611b940a9024)) (.leaf 0x33e958e5625)) (.fork
      (.leaf 0x4c8cd31) (.leaf 0x163c58c93dd4978af2)))) (.fork (.fork (.fork (.fork
      (.leaf 0x3af8ebc) (.leaf 0xc38af66bd64a21)) (.leaf 0xc3a548f)) (.fork (.fork
      (.leaf 0xe9f2e9cac1) (.leaf 0x2f595e5d616)) (.leaf 0xbca2f00ae1))) (.fork (.fork (.fork
      (.leaf 0xbdf6f7b) (.leaf 0x2f73bd9ef515ef55fe52bd1b9413cdf931f4bb32bd4acb))
      (.leaf 0x33d9bd9ef59)) (.fork (.leaf 0x2f5940cd011) (.leaf 0x3261)))))) (.fork (.fork (.fork
      (.fork (.fork (.fork (.leaf 0x2b30aca) (.leaf 0x3252c36177e588549a52191b14080a21))
      (.leaf 0xc3e51cf)) (.fork (.fork (.leaf 0xc3dc145) (.leaf 0x3259))
      (.leaf 0x177c58014844040a23))) (.fork (.fork (.fork (.leaf 0x499525f)
      (.leaf 0x2f10bba2b00ab6)) (.leaf 0x30df58ad611)) (.fork (.fork (.leaf 0x355f2f3cbc5)
      (.leaf 0x160c)) (.leaf 0xc97b25452693233aa8d2e)))) (.fork (.fork (.fork (.fork
      (.leaf 0x3a6ce95) (.leaf 0x5df56145211025293ca21)) (.leaf 0x2f59528d487)) (.fork (.fork
      (.leaf 0x30df2934a2d) (.leaf 0xbd917a552b54955211016)) (.leaf 0x17965e3178243bcb02))) (.fork
      (.fork (.fork (.leaf 0x17aa5ea17a65e917a2) (.leaf
      (words [0xa92e74b032b2ca2d, 0xcdf93784d1f31f4b, 0x8f93184c591b9405, 0x75e717975e217875,
      0x270c9bb0e1bdb2f6, 0xd5a3566cf97]))) (.leaf 0x30cdbd46f47)) (.fork (.leaf 0x16113a8cdef)
      (.leaf 0xc969321))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x3474d19)
      (.leaf 0xc38d4ad523d3173a7cba728b4933)) (.leaf 0x178f4c8526b)) (.fork (.fork
      (.leaf 0x131528b4965) (.leaf 0x5e04d1d)) (.leaf 0x34c8d283478c53))) (.fork (.fork (.fork
      (.leaf 0x52954a3) (.leaf 0x5e8179e5e7179a)) (.leaf 0x30d55e6d789)) (.fork
      (.leaf 0x178d349cc7d) (.leaf 0x3568d5794af2f10a48)))) (.fork (.fork (.fork (.fork
      (.leaf 0x40a90284099024) (.leaf 0xc976f67bd44bca2f20bb1)) (.leaf 0xd59d4af)) (.fork (.fork
      (.leaf 0x160d2ea4af5) (.leaf 0x1021)) (.leaf 0x17aa5e8126937e8c7e))) (.fork (.fork (.fork
      (.leaf 0x326cc9ab268c99b264) (.leaf 0x163e46e4df92f14acc)) (.leaf 0x33d9c37f0d9)) (.fork
      (.leaf 0x325b40f5025) (.leaf 0x33ec2ee8a3e))))))

/-- A part of `db8_52`. -/
def db8_52_8 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x2914a41)
      (.leaf 0x5df561452654874c34a21)) (.leaf 0xc3751af)) (.fork (.fork (.leaf 0x2f63)
      (.leaf 0xa45)) (.leaf 0xdfa37c0945))) (.fork (.fork (.fork (.leaf 0x46ed1b5)
      (.leaf 0xd5a3566cf96f6c5ee17b65ead1c546e5017347cc7d)) (.leaf 0x30df58ad60b)) (.fork (.fork
      (.leaf 0x30e12f14ba7) (.leaf 0x3252)) (.leaf 0xc973252526131d3aa0d2c)))) (.fork (.fork (.fork
      (.fork (.leaf 0x3788de0) (.leaf 0xc96b0dcc36977e52794864c893204c60ea22914a21))
      (.leaf 0xc96d323)) (.fork (.fork (.leaf 0x2f652924a21) (.leaf 0x58b96244991262))
      (.leaf 0x161458296004394af2))) (.fork (.fork (.fork (.leaf 0x5e0d77f)
      (.leaf 0xc372f5d526148b46e5016)) (.leaf 0x32755ef5795)) (.fork (.leaf 0x4c84ead)
      (.leaf 0x179c4f9926b37d8c7a))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x3148c50)
      (.leaf 0x30dcc36b0d4bd7af585df9622587148640d50172f04a21)) (.leaf 0x161b4c8d265)) (.fork
      (.fork (.leaf 0x40cca43) (.leaf 0xcf6548b)) (.leaf 0x17b058d11c04110a53))) (.fork (.fork
      (.fork (.leaf 0x524548f) (.leaf 0xc96f2545e2160a581d49846e502a)) (.leaf 0x2f5d5e7577f))
      (.fork (.leaf 0x161b34ccc75) (.leaf 0xc3d30ea523d3122e98a2a)))) (.fork (.fork (.fork (.fork
      (.leaf 0x3d78f5c) (.leaf 0x2f67527d48a521930c3a88143)) (.leaf 0x325d52b5499)) (.fork (.fork
      (.leaf 0x46bcbc1) (.leaf 0xbd65796)) (.leaf 0x11ba46c10d1))) (.fork (.fork (.fork
      (.leaf 0x30f0c3bb0ecc3ab0e8) (.leaf 0x179d58a5625582d1b937e4af8)) (.leaf 0x3255c3670cf))
      (.fork (.leaf 0x30d540cd021) (.leaf 0x5e217865255021)))))) (.fork (.fork (.fork (.fork (.fork
      (.fork (.leaf 0x2c0caff) (.leaf 0x325c5e5d7875df51bb)) (.leaf 0xc9851bb)) (.fork (.fork
      (.leaf 0xab924f4933) (.leaf 0x325b)) (.leaf 0x178c58414944080a2d))) (.fork (.fork (.fork
      (.leaf 0x4c3d30d) (.leaf 0xbd8560752511b9)) (.leaf 0x325b58bd617)) (.fork (.fork
      (.leaf 0x4c34d1d) (.leaf 0x1791)) (.leaf 0xed63b30de1)))) (.fork (.fork (.fork (.fork
      (.leaf 0x3a94ea1) (.leaf 0x325bbd954854c3930c)) (.leaf 0x30d7528d48f)) (.fork (.fork
      (.leaf 0xc492b34ab9) (.leaf 0x410cd503538acd2b04ab9)) (.leaf 0xc9d30f8bdf11cb))) (.fork
      (.fork (.fork (.leaf 0xbd76f59) (.leaf 0xbd7549b526149552411b9)) (.leaf 0x30e1bd96f47))
      (.fork (.leaf 0x17bd3b5cdf9) (.leaf 0x5ec13e549a8afe))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x349cd25) (.leaf 0x177e527d48f4c3102a3a88d2628b4a21)) (.leaf 0xbdad30d)) (.fork
      (.fork (.leaf 0x5e14a2d) (.leaf 0x355f)) (.leaf 0x102440690103d2caca))) (.fork (.fork (.fork
      (.leaf 0x584560d) (.leaf 0xc9db274c9c326e)) (.leaf 0x30df5ead789)) (.fork
      (.leaf 0x2f753544d1f) (.leaf 0x162a52b91b640e8a4b)))) (.fork (.fork (.fork (.fork
      (.leaf 0x40fd039) (.leaf 0xbdaaf5d5229323)) (.leaf 0x2f595875607)) (.fork (.fork
      (.leaf 0x17892ea4aff) (.leaf 0x2f67)) (.leaf 0xbdaaf6052293093a68d1e))) (.fork (.fork (.fork
      (.leaf 0xd5bf569) (.leaf 0x46e4df92f14b03)) (.leaf 0x33e5c9a7255)) (.fork (.leaf 0xbd651ad)
      (.leaf 0x16145828af2))))))

/-- A part of `db8_52`. -/
def db8_52_9 : Bank ℕ :=
  .fork db8_52_7 db8_52_8

/-- A part of `db8_52`. -/
def db8_52_10 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x28b0a2a) (.leaf 0x5e416145261024))
      (.leaf 0xc3551ad)) (.fork (.fork (.leaf 0x17a7) (.leaf 0x11b9)) (.leaf 0xc7e31d093b))) (.fork
      (.fork (.fork (.leaf 0x46c51ad) (.leaf 0x17ab5e2577c46e4afc)) (.leaf 0x30d55875611)) (.fork
      (.fork (.leaf 0x2f672f1cb9f) (.leaf 0x1499)) (.leaf 0xc39b0dc52513153a90d28)))) (.fork (.fork
      (.fork (.fork (.leaf 0x3564d57) (.leaf 0x177d585149f523d3224c34a21)) (.leaf 0xc965321))
      (.fork (.fork (.leaf 0x2f592904a21) (.leaf 0x2f585df16295819486)) (.leaf 0x527949452290db)))
      (.fork (.fork (.fork (.leaf 0x58fd63d) (.leaf 0xbd75499524531746e4a21))
      (.leaf 0x325b5e95797)) (.fork (.leaf 0x4c3ce99) (.leaf 0x325ac3791b9))))) (.fork (.fork
      (.fork (.fork (.fork (.leaf 0x2f40bce) (.leaf 0xd3234a0d1e)) (.leaf 0x527d321)) (.fork (.fork
      (.leaf 0xd57297c93d) (.leaf 0x1035)) (.leaf 0x17aa58b91ba40f8a4b))) (.fork (.fork (.fork
      (.leaf 0x521d485) (.leaf 0x37e8df0)) (.leaf 0x2f515e4577d)) (.fork (.leaf 0x1607347cc75)
      (.leaf 0x17b85eb93e749a0afc)))) (.fork (.fork (.fork (.fork (.leaf 0x3b4ced1)
      (.leaf 0x2f655214a21)) (.leaf 0xc3cd495)) (.fork (.fork (.leaf 0xed12f64ac1) (.leaf 0x178f))
      (.leaf 0x103e40d0f55))) (.fork (.fork (.fork (.leaf 0xc3770d7) (.leaf 0xcfbb3e42ef0a40))
      (.leaf 0x33e5bdc6f5d)) (.fork (.leaf 0x2f6b40fd017) (.leaf 0x4149048)))))) (.fork (.fork
      (.fork (.fork (.fork (.fork (.leaf 0x2be4af3) (.leaf 0xbd4577d58554995218a21))
      (.leaf 0xc96d1b5)) (.fork (.fork (.leaf 0x3273) (.leaf 0x11b5))
      (.leaf 0x178858314904070a2b))) (.fork (.fork (.fork (.leaf 0x49bd269)
      (.leaf 0x5e2160649ad1b94040f712c0ca23)) (.leaf 0x325b58ad615)) (.fork (.fork
      (.leaf 0x1043352cc47) (.leaf 0x14ae)) (.leaf 0x356acfb93473b48d56)))) (.fork (.fork (.fork
      (.fork (.leaf 0x3a90ea23a80e9e) (.leaf 0xc9697a45e5d6154994a4f)) (.leaf 0x2f6752bd487))
      (.fork (.fork (.leaf 0x32552904a37) (.leaf 0x5e91782529549f521d016))
      (.leaf 0xc96b0debd891b9))) (.fork (.fork (.fork (.leaf 0x5ef57b9) (.leaf
      (words [0x1f31f4bc52bf0af5, 0x926e46e501737e4d, 0x8155fe52153184c5, 0x85e717975e1d6115,
      0xe8c3870d9bd757b, 0xd59b26ec3bb]))) (.leaf 0x30d5bd86f49)) (.fork (.leaf 0x17833a64df9)
      (.leaf 0xcfb93453b48d56))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x347cd1d)
      (.leaf 0x585549e52110244040a21)) (.leaf 0xbd6530b)) (.fork (.fork (.leaf 0x588ca45)
      (.leaf 0xcfbf275c94d7be5e5978e2ec4afd)) (.leaf 0x3ab8ea43a68dcf))) (.fork (.fork (.fork
      (.leaf 0x581d603) (.leaf 0x2f6abd9af64)) (.leaf 0x30df5e8d787)) (.fork (.leaf 0x17bd3564c7d)
      (.leaf 0x5df14844040a23)))) (.fork (.fork (.fork (.fork (.leaf 0x40d502f) (.leaf
      (words [0xc52f04b03292c931, 0x560652b131d40e0b, 0x35ef5d5e7978858e, 0xdcf6726ac9a30dfc,
      0x33e]))) (.leaf 0x2f595895603)) (.fork (.fork (.leaf 0x162b2f1caf5) (.leaf 0x522d017))
      (.leaf 0x17a25e6126d))) (.fork (.fork (.fork (.leaf 0xcfbf3ed) (.leaf 0x17ab5e0d1b92bf8afc))
      (.leaf 0x3561c3b70e3)) (.fork (.leaf 0x326340fd02b) (.leaf 0x17b049a8afe))))))

/-- A part of `db8_52`. -/
def db8_52_11 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x2950a52) (.leaf 0x17895265491))
      (.leaf 0xc3951b9)) (.fork (.fork (.leaf 0xc354145) (.leaf 0x2f61)) (.leaf 0x126e4990965)))
      (.fork (.fork (.fork (.leaf 0x47051bf) (.leaf 0x46e4ed63b50d5a3560bc42b84a5f251c931))
      (.leaf 0x30df58a560d)) (.fork (.fork (.leaf 0x325b2f24bb1) (.leaf 0x1013))
      (.leaf 0xc97b254526931f3aa8d2e)))) (.fork (.fork (.fork (.fork (.leaf 0x37ecdf5)
      (.leaf 0x52110244040a21)) (.leaf 0x178f526d3e5)) (.fork (.fork (.leaf 0x30d528fca2d)
      (.leaf 0xc355606)) (.leaf 0x17925e2177e43b4afe))) (.fork (.fork (.fork (.leaf 0x5e35789)
      (.leaf 0x2f61581d1b9)) (.leaf 0x33ed5ee579b)) (.fork (.leaf 0x14a53ad4de3)
      (.leaf 0xbd6130d))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x31d4c73)
      (.leaf 0xbd71486521130b3a58e943468d18)) (.leaf 0x17874c4d269)) (.fork (.fork
      (.leaf 0x46bca43) (.leaf 0xcf65606)) (.leaf 0x17ba58f91ca4138a5f))) (.fork (.fork (.fork
      (.leaf 0x526d499) (.leaf 0x58b962c58a9628)) (.leaf 0x30d55e75787)) (.fork
      (.leaf 0x17813474c7d) (.leaf 0x33eccf894a52ee8a3e)))) (.fork (.fork (.fork (.fork
      (.leaf 0x405d013) (.leaf 0x5214ea22884143)) (.leaf 0xc9bd49b)) (.fork (.fork
      (.leaf 0x131f2eccae1) (.leaf 0x30d4)) (.leaf 0x16265871263))) (.fork (.fork (.fork
      (.leaf 0xc95f255) (.leaf 0x177c58594995251020)) (.leaf 0x33d9c38f0d5)) (.fork
      (.leaf 0x30df40f5021) (.leaf 0x5ec16344701044)))))) (.fork (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x2f00bbe2ef0bba) (.leaf 0x325dc963256bd9ef5d58b1628580cbcb2b30a21))
      (.leaf 0x33e747151af)) (.fork (.fork (.leaf 0xb9d2884931) (.leaf 0x162d))
      (.leaf 0x179058514984090a37))) (.fork (.fork (.fork (.leaf 0x4c893204c7931c)
      (.leaf 0x2f5d5e1977c527949a521948446e5016)) (.leaf 0x326d58e561b)) (.fork (.fork
      (.leaf 0x4c5cd29) (.leaf 0xb03)) (.leaf 0x11ce47110d9)))) (.fork (.fork (.fork (.fork
      (.leaf 0x3ab4eab) (.leaf 0x2f665254bcb)) (.leaf 0x30e152b548f)) (.fork (.fork
      (.leaf 0xd552f64ab7) (.leaf 0x2f595ead49e)) (.leaf 0xbc62ef0adf2b08ab8))) (.fork (.fork
      (.fork (.leaf 0xbd9ef65) (.leaf 0xd5a3566cf96f7dbdb17b85ead77f46e5017347cc7d))
      (.leaf 0x3255bd76f53)) (.fork (.leaf 0x126b3dccf55) (.leaf 0xd5814ad2f18a4a))))) (.fork
      (.fork (.fork (.fork (.fork (.leaf 0x34ccd2d) (.leaf 0x13203a88d27)) (.leaf 0xc355319))
      (.fork (.fork (.leaf 0x5e8ca4f) (.leaf 0xc38ef585239484)) (.leaf 0x4c893184c390cf))) (.fork
      (.fork (.fork (.leaf 0x586d617) (.leaf 0x325b58d160a46e4af9)) (.leaf 0x30f95ef578d)) (.fork
      (.leaf 0xf5d3784dc3) (.leaf 0x58f91ca4138a5d)))) (.fork (.fork (.fork (.fork
      (.leaf 0x4125043) (.leaf 0x3568d50)) (.leaf 0x2f6758a55ff)) (.fork (.fork
      (.leaf 0x17a32f1cb03) (.leaf 0x1017)) (.leaf 0x2f62bd6130d))) (.fork (.fork (.fork
      (.leaf 0x1613) (.leaf 0x30df46e4def)) (.leaf 0x3569cfb73d9)) (.fork (.leaf 0xbd851af)
      (.leaf 0x30debd1d48f4c391b93a50d18))))))

/-- A part of `db8_52`. -/
def db8_52_12 : Bank ℕ :=
  .fork db8_52_10 db8_52_11

/-- A part of `db8_52`. -/
def db8_52_13 : Bank ℕ :=
  .fork db8_52_9 db8_52_12

/-- A part of `db8_52`. -/
def db8_52_14 : Bank ℕ :=
  .fork db8_52_6 db8_52_13

/-- A part of `db8_52`. -/
def db8_52_15 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x24c8930) (.leaf 0x325bc37549446e4a21))
      (.leaf 0xbdad1b9)) (.fork (.fork (.leaf 0x1633) (.leaf 0x46e4af9)) (.leaf 0xb022be0931)))
      (.fork (.fork (.fork (.leaf 0x43690d8) (.leaf 0x163c4978af2)) (.leaf 0x2f7358e5605)) (.fork
      (.fork (.leaf 0x2f472e9cb9d) (.leaf 0x1491)) (.leaf 0xc3830d652393133a78d22)))) (.fork (.fork
      (.fork (.fork (.leaf 0x34ccd31) (.leaf 0x5df5615527d4843a88a21)) (.leaf 0xc395317)) (.fork
      (.fork (.leaf 0x5edca5f) (.leaf 0x2f595895606)) (.leaf 0x526148e52110d9))) (.fork (.fork
      (.fork (.leaf 0x58ad629) (.leaf 0x325b5e1d60a581d49946e502a)) (.leaf 0x32535e6d791)) (.fork
      (.leaf 0x4994def) (.leaf 0x585160a4394af2))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x2f04bbd) (.leaf 0x49b9264)) (.leaf 0x522530f)) (.fork (.fork (.leaf 0xbb328dc933)
      (.leaf 0xbc5)) (.leaf 0x17a058911b040d0a3f))) (.fork (.fork (.fork (.leaf 0x4d19344)
      (.leaf 0x17865255021)) (.leaf 0x33e558d5621)) (.fork (.fork (.leaf 0x4c84d33) (.leaf 0x0))
      (.leaf 0x163e58d13db4980af4)))) (.fork (.fork (.fork (.fork (.leaf 0x3ad0eb2)
      (.leaf 0x2f655255485)) (.leaf 0x30df52bd495)) (.fork (.fork (.leaf 0xdc52b34ac3)
      (.leaf 0xc98af595e5d616)) (.leaf 0xbc62ef0ae12b08ab8))) (.fork (.fork (.fork
      (.leaf 0x2f74bdcaf70bdbaf6c) (.leaf 0x46e504f3b58ed43568d582f10acb)) (.leaf 0x325bbd96f53))
      (.fork (.leaf 0x17914094f71) (.leaf 0x46e91b0)))))) (.fork (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x2b08ac0) (.leaf 0xbd7af585df96215219035405ca21)) (.leaf 0xc3bd1c5)) (.fork (.fork
      (.leaf 0xc3ac143) (.leaf 0x3257)) (.leaf 0x1782581948a4058a21))) (.fork (.fork (.fork
      (.leaf 0x4991262498125e) (.leaf 0x33ee3b48d56)) (.leaf 0x30df58a5611)) (.fork (.fork
      (.leaf 0x33ef2f6cbbd) (.leaf 0x1789)) (.leaf 0xc97325252613233aa0d2c)))) (.fork (.fork (.fork
      (.fork (.leaf 0x3a64e95) (.leaf 0xbd92f595df5614521102a293ca21)) (.leaf 0x2f595295485))
      (.fork (.fork (.leaf 0x30e12924a2b) (.leaf 0xbd657a1)) (.leaf 0x17925e2177e43bcafe))) (.fork
      (.fork (.fork (.leaf 0x17a05e7979c5e69798) (.leaf 0xc94ef5d5e45788583149e46e502a))
      (.leaf 0x356f5efd7ab)) (.fork (.leaf 0x16073a6cdf1) (.leaf 0x3254526931f3aa8d2e))))) (.fork
      (.fork (.fork (.fork (.fork (.leaf 0x31fcc7d) (.leaf 0xe9f348cba7)) (.leaf 0x17914c75269))
      (.fork (.fork (.leaf 0x46e4a4f) (.leaf 0x2f65bd6178c5df549e)) (.leaf 0x34c0d263470c53)))
      (.fork (.fork (.fork (.leaf 0x52914a2) (.leaf 0x5e597945e4178e)) (.leaf 0x30d75e6d787))
      (.fork (.leaf 0x178b349cc7d) (.leaf 0x356ad5814ad2f18a4a)))) (.fork (.fork (.fork (.fork
      (.leaf 0x408501d) (.leaf 0xc9570d85e59622587149a52191b140d50204068bc12c08a21))
      (.leaf 0xcf854a3)) (.fork (.fork (.leaf 0x160b2e9caf3) (.leaf 0x101d))
      (.leaf 0x17a85e7926937e0c7c))) (.fork (.fork (.fork (.leaf 0xc98f25d)
      (.leaf 0x163e49811b92bd0acc)) (.leaf 0x33d9c3870d7)) (.fork (.leaf 0x325940d502b)
      (.leaf 0x2938a44))))))

/-- A part of `db8_52`. -/
def db8_52_16 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x2914a3f)
      (.leaf 0x582d499521d1bb40fd0162f18a4a)) (.leaf 0xc36d1b1)) (.fork (.fork (.leaf 0x2f5b)
      (.leaf 0xa43)) (.leaf 0xdf837b8945))) (.fork (.fork (.fork (.leaf 0x46e51b5)
      (.leaf 0xcf654af5294de3)) (.leaf 0x30dd5895611)) (.fork (.fork (.leaf 0x30df2f1cba7)
      (.leaf 0x3255)) (.leaf 0xc38b0d852413193a80d24)))) (.fork (.fork (.fork (.fork
      (.leaf 0x3738dcc) (.leaf 0x2f5352113224c8530c)) (.leaf 0xc96d31f)) (.fork (.fork
      (.leaf 0x2f5d2904a23) (.leaf 0x1786582948a5219021)) (.leaf 0x161a5841606438caf8))) (.fork
      (.fork (.fork (.leaf 0x5e0d77d) (.leaf 0x580948b405ca23)) (.leaf 0x32675ebd791)) (.fork
      (.leaf 0x4c64ea3) (.leaf 0x16284f6926537a8c6e))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x3120c46) (.leaf 0xc969615527948440a90244040a21)) (.leaf 0x16114c65265)) (.fork
      (.fork (.leaf 0xed3297c947) (.leaf 0x103b)) (.leaf 0x17ae58c91be4108a53))) (.fork (.fork
      (.fork (.leaf 0x5251492524148e) (.leaf 0x126f46e4b03)) (.leaf 0x2f595e8577f)) (.fork
      (.leaf 0x161b34c4c73) (.leaf 0xbdf2f72521530c)))) (.fork (.fork (.fork (.fork
      (.leaf 0x3d50f52) (.leaf 0xc38ef67)) (.leaf 0x3255529549b)) (.fork (.fork (.leaf 0x46bcbbf)
      (.leaf 0x5e193184c590213a90d28)) (.leaf 0x11b846b90d1))) (.fork (.fork (.fork
      (.leaf 0xc38f0e1) (.leaf 0x162b46e4af5)) (.leaf 0x3253c35f0cd)) (.fork (.leaf 0x30d540cd01d)
      (.leaf 0x17885e194954084a2b)))))) (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x2c0cafd)
      (.leaf 0x177d58554995218a21)) (.leaf 0xc9851b9)) (.fork (.fork (.leaf 0xab724ec931)
      (.leaf 0x30e5)) (.leaf 0x178858314904070a2d))) (.fork (.fork (.fork (.leaf 0x4c3d30b)
      (.leaf 0x3262c9616214c893204c610263a88d26)) (.leaf 0x325d58a5615)) (.fork (.fork
      (.leaf 0x49bcc7d) (.leaf 0x17a4)) (.leaf 0xed03b18de12b00944)))) (.fork (.fork (.fork (.fork
      (.leaf 0x3a8cea1) (.leaf 0x2f6abd8148a4c3930c3a68d1e)) (.leaf 0x30d5529548f)) (.fork (.fork
      (.leaf 0xc472b2cab7) (.leaf 0x10433b30eca2b34ac3)) (.leaf 0xc9ab0eebdc91c1))) (.fork (.fork
      (.fork (.leaf 0x2f60bd7af5cbd6af58) (.leaf 0xc94f0d9bd75788583549846e5024))
      (.leaf 0x30ddbd66f49)) (.fork (.leaf 0x17bd3b54df9) (.leaf 0x58f13dd4978af2))))) (.fork
      (.fork (.fork (.fork (.fork (.leaf 0x34a4d23) (.leaf 0x2f6abd8148a4c8d30c3a88d26))
      (.leaf 0xbda530d)) (.fork (.fork (.leaf 0x58c4a55) (.leaf 0x3560)) (.leaf 0x40a90204058f49)))
      (.fork (.fork (.fork (.leaf 0x584560b) (.leaf 0x3262c97325a)) (.leaf 0x30e15e95787)) (.fork
      (.leaf 0x2f733544d1d) (.leaf 0x179a52891aa40b8a45)))) (.fork (.fork (.fork (.fork
      (.leaf 0x40f5039) (.leaf 0x33e5bd75639581960552153222ecca22)) (.leaf 0x2f5d5875605)) (.fork
      (.fork (.leaf 0x177f2e7caff) (.leaf 0x149f)) (.leaf 0xbd9af5c52193093a58d1a))) (.fork (.fork
      (.fork (.leaf 0x356ed5b356ad5a3566) (.leaf 0xafc2bc8aca)) (.leaf 0x33d9c96f255)) (.fork
      (.leaf 0xbd651ab) (.leaf 0xeac3a88e98))))))

/-- A part of `db8_52`. -/
def db8_52_17 : Bank ℕ :=
  .fork db8_52_15 db8_52_16

/-- A part of `db8_52`. -/
def db8_52_18 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x2888a20) (.leaf 0x149a5241486))
      (.leaf 0xc3551ab)) (.fork (.fork (.leaf 0x1799) (.leaf 0x58a51b9)) (.leaf 0xc7c31c893b)))
      (.fork (.fork (.fork (.leaf 0x46c51ab) (.leaf 0x33edcf957a05e7926f2bf8afc))
      (.leaf 0x30d9588560d)) (.fork (.fork (.leaf 0x2f5d2ef4b9f) (.leaf 0x325c))
      (.leaf 0xc38b0d852413153a80d24)))) (.fork (.fork (.fork (.fork (.leaf 0x3568d583558d54)
      (.leaf 0x177e527d4844c8930c3a88a21)) (.leaf 0xc95d321)) (.fork (.fork (.leaf 0x2f5328dca23)
      (.leaf 0x33db58a5013)) (.leaf 0x526949052190db))) (.fork (.fork (.fork (.leaf 0x58e5635)
      (.leaf 0x581d1b940a8a21)) (.leaf 0x325b5e8d797)) (.fork (.leaf 0x4c34e9b)
      (.leaf 0x3252c3591b12ee8a3e))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x2f2cbc7)
      (.leaf 0x2f6452113234c5d30c)) (.leaf 0x5275321)) (.fork (.fork (.leaf 0xd2528b493d)
      (.leaf 0x126d)) (.leaf 0x5e9962a52b91b640e8a4b))) (.fork (.fork (.fork
      (.leaf 0x52294885219484) (.leaf 0x31f8c74)) (.leaf 0x2f495e2577f)) (.fork
      (.leaf 0x1605347cc73) (.leaf 0x17ba5ec13e549a8afe)))) (.fork (.fork (.fork (.fork
      (.leaf 0x3b58ed43b48ed0) (.leaf 0x4c5ce97)) (.leaf 0xc3cd491)) (.fork (.fork
      (.leaf 0xec92f44ac3) (.leaf 0xbd64b03)) (.leaf 0x103c40c8f55))) (.fork (.fork (.fork
      (.leaf 0xc3670d7) (.leaf 0x356058a94ae46e4bc6)) (.leaf 0x33dbbd9ef5d)) (.fork
      (.leaf 0x2f6140d5017) (.leaf 0x40f9034)))))) (.fork (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x2bd4af3) (.leaf 0x2f65bd457975df51bb)) (.leaf 0xc9651af)) (.fork (.fork
      (.leaf 0x3265) (.leaf 0xbca)) (.leaf 0x1786582948e4068a2b))) (.fork (.fork (.fork
      (.leaf 0x49ad269) (.leaf 0xc3bb0eac3a30d9bdb2f5d5e7161158195fe52911b9))
      (.leaf 0x3259589561b)) (.fork (.fork (.leaf 0xea13494c3f) (.leaf 0x178c))
      (.leaf 0x356acfb93453b48d56)))) (.fork (.fork (.fork (.fork (.leaf 0x3a6ce99)
      (.leaf 0x325ac3730da5e917975df949e52193224c60ea23498a21)) (.leaf 0x2f6552b5485)) (.fork
      (.fork (.leaf 0x325328fca35) (.leaf 0xc3994ae523caf9)) (.leaf 0xc9530d8bd711b12ef0a40)))
      (.fork (.fork (.fork (.leaf 0x17be5ef17ba5ee17b6) (.leaf 0x30e1bd9ef4746e4ba7))
      (.leaf 0x30d5bd66f49)) (.fork (.leaf 0x16373b34def) (.leaf 0xd57933d3b18d4a))))) (.fork
      (.fork (.fork (.fork (.fork (.leaf 0x347cd1b) (.leaf 0x161552794844c390244040a21))
      (.leaf 0xbd65309)) (.fork (.fork (.leaf 0x5874a45) (.leaf 0x2f5dbd4cb9f))
      (.leaf 0x3ab0ea23a60dcf))) (.fork (.fork (.fork (.leaf 0x1606581160258015fe)
      (.leaf 0xbd82f5ebd72f58)) (.leaf 0x30df5ead785)) (.fork (.leaf 0x179734ccc7f)
      (.leaf 0x5df14844040a21)))) (.fork (.fork (.fork (.fork (.leaf 0x40ad027) (.leaf 0x1631))
      (.leaf 0x2f5958955ff)) (.fork (.fork (.leaf 0x16292f14af3) (.leaf 0x2f48))
      (.leaf 0x17aa5e8126b37e8c7e))) (.fork (.fork (.fork (.leaf 0x33e8cf9b3e4cf8b3e0)
      (.leaf 0x149e5269485)) (.leaf 0x33edc3d70d7)) (.fork (.leaf 0x325b40f502b)
      (.leaf 0x58696105818af8))))))

/-- A part of `db8_52`. -/
def db8_52_19 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x293ca4b) (.leaf 0xc35949952451b1))
      (.leaf 0xc37d1bb)) (.fork (.fork (.leaf 0xc35c143) (.leaf 0x2f5f)) (.leaf 0x126e4990963)))
      (.fork (.fork (.fork (.leaf 0x46ed1b9) (.leaf 0xcfb8ed22f6cae1297c931))
      (.leaf 0x30e158a560b)) (.fork (.fork (.leaf 0x325b2f1cbb1) (.leaf 0x1010))
      (.leaf 0xc973252526131f3aa0d2c)))) (.fork (.fork (.fork (.fork (.leaf 0x37c4def)
      (.leaf 0xbd617a45850a4f)) (.leaf 0x162b52bd3dd)) (.fork (.fork (.leaf 0x30cf28dca2d)
      (.leaf 0x5819487)) (.leaf 0x17905e1977c43b4afc))) (.fork (.fork (.fork (.leaf 0x5e35787)
      (.leaf 0x160752651b9)) (.leaf 0x33e55ec579d)) (.fork (.leaf 0x148f3a7cde1)
      (.leaf 0x2f64521130b3a50d18))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x31d4c71)
      (.leaf 0xc39b0dc52513224c613163ab0d30)) (.leaf 0x58b5265)) (.fork (.fork (.leaf 0x40f4a4f)
      (.leaf 0xcf65485)) (.leaf 0x17ba58f91ca4138a5d))) (.fork (.fork (.fork
      (.leaf 0x527949c5269498) (.leaf 0x5891622588161c)) (.leaf 0x30cd5e45787)) (.fork
      (.leaf 0x16393544c75) (.leaf 0x33eecf914a32ef0a40)))) (.fork (.fork (.fork (.fork
      (.leaf 0x405d011) (.leaf 0x3258c3597a85e8960a527948a4c893204c6503f4058eae3a78d323488bcb))
      (.leaf 0xc9ad49f)) (.fork (.fork (.leaf 0x13152ea4ae1) (.leaf 0x130d))
      (.leaf 0x162e589126137c0c74))) (.fork (.fork (.fork (.leaf 0xc957253)
      (.leaf 0xc96d7ab5e891b92be0af2)) (.leaf 0x325bc3870cf)) (.fork (.leaf 0x30df40f501d)
      (.leaf 0x5e2160c524101c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x2ec8bb0)
      (.leaf 0xbd456032bf8acc28dc933)) (.leaf 0xc9d51cf)) (.fork (.fork (.leaf 0xadf258c931)
      (.leaf 0x103d)) (.leaf 0x1796586949e40a8a35))) (.fork (.fork (.fork (.leaf 0x4c65317)
      (.leaf 0xc35ef5d521131746e5016)) (.leaf 0x326358bd61b)) (.fork (.fork (.leaf 0x4c5cd27)
      (.leaf 0x1629)) (.leaf 0x10524120f5f)))) (.fork (.fork (.fork (.fork (.leaf 0x3abcea9)
      (.leaf 0xc3830d652553233a60d1c)) (.leaf 0x30df52bd48f)) (.fork (.fork (.leaf 0xd4d2f44ab9)
      (.leaf 0xbd657ab585549e)) (.leaf 0xbc42ee8adf2b00ab6))) (.fork (.fork (.fork
      (.leaf 0x2f6abda2f66bd92f62) (.leaf 0xbd7549852411b9)) (.leaf 0x3253bd66f53)) (.fork
      (.leaf 0x33d93af4eb3) (.leaf 0xcfb14a52ee8a3e))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x34c4d2d) (.leaf 0x5df5615527d48f3a88d2628b4a21)) (.leaf 0xc375317)) (.fork (.fork
      (.leaf 0x5e7ca45) (.leaf 0x33e0cf6f26ebd617965e3962b589548f5210eaf34ccc73))
      (.leaf 0x4c813164c310cf))) (.fork (.fork (.fork (.leaf 0x586d615)
      (.leaf 0xc96979a581d48a52191b940a8a21)) (.leaf 0x30eb5ebd787)) (.fork (.leaf 0x3277356cd33)
      (.leaf 0x5eb91be4108a55)))) (.fork (.fork (.fork (.fork (.leaf 0x40fd03d)
      (.leaf 0x58d12652bd0af2)) (.leaf 0x2f615895607)) (.fork (.fork (.leaf 0x17a32f14b03)
      (.leaf 0x1487)) (.leaf 0xbdaaf60522930b3a68d1e))) (.fork (.fork (.fork (.leaf 0x582c143)
      (.leaf 0x17ab58bd1b9)) (.leaf 0x3561cf973db)) (.fork (.leaf 0xbd7d1b1)
      (.leaf 0x409101a4040aca))))))

/-- A part of `db8_52`. -/
def db8_52_20 : Bank ℕ :=
  .fork db8_52_18 db8_52_19

/-- A part of `db8_52`. -/
def db8_52_21 : Bank ℕ :=
  .fork db8_52_17 db8_52_20

/-- A part of `db8_52`. -/
def db8_52_22 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x2518944) (.leaf 0x13204c5930c))
      (.leaf 0xbdcd1c5)) (.fork (.fork (.leaf 0x5e24145) (.leaf 0x1625586d1b9))
      (.leaf 0x2bf8af42b30933))) (.fork (.fork (.fork (.leaf 0x43b90ec) (.leaf 0x355e3b18d4a))
      (.leaf 0x2f7558e5607)) (.fork (.fork (.leaf 0x2f512ec4b9d) (.leaf 0x3263))
      (.leaf 0xc39b0dc52513133a90d28)))) (.fork (.fork (.fork (.fork (.leaf 0x3540d4e3530d4a)
      (.leaf 0x5e4577d585149f523d3233a8ca21)) (.leaf 0xc37d319)) (.fork (.fork
      (.leaf 0x2f4928b4a23) (.leaf 0x5df96025219012)) (.leaf 0x527949452290d9))) (.fork (.fork
      (.fork (.leaf 0x58bd62b) (.leaf 0xc96978c58411b9)) (.leaf 0x325d5e95791)) (.fork
      (.leaf 0x49bcdf9) (.leaf 0x5e2177e43bcafe))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x2f1cbc5) (.leaf 0xc98b25852793224c813183a88d26)) (.leaf 0x524d317)) (.fork (.fork
      (.leaf 0xbd92974931) (.leaf 0x1321)) (.leaf 0x5e7162052911ac40c0a45))) (.fork (.fork (.fork
      (.leaf 0x4f753db) (.leaf 0x325b582926446e4df031d0af9)) (.leaf 0x356158d562b)) (.fork
      (.leaf 0x148f348cc65) (.leaf 0x163e58d13dd4980af4)))) (.fork (.fork (.fork (.fork
      (.leaf 0x3b30eca3b20ec6) (.leaf 0x2f6abd994854c6130e4c30ea23a58d26)) (.leaf 0xc3a5495))
      (.fork (.fork (.leaf 0xebf2f1cac3) (.leaf 0x585560b)) (.leaf 0x103c40c8f53))) (.fork (.fork
      (.fork (.leaf 0xc33b0cc) (.leaf 0x17b7)) (.leaf 0x33dbbd96f59)) (.fork (.leaf 0x2f5940cd013)
      (.leaf 0x47391c4)))))) (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x2b34acb)
      (.leaf 0x17905df56144090a21)) (.leaf 0xc95d1af)) (.fork (.fork (.leaf 0x3251) (.leaf 0x11ba))
      (.leaf 0x177e58094864048a23))) (.fork (.fork (.fork (.leaf 0x4995261)
      (.leaf 0x1788581931749ad1b94040f712c0ca23)) (.leaf 0x30f158e5611)) (.fork (.fork
      (.leaf 0xde3319cc3f) (.leaf 0x1611)) (.leaf 0x355ecf8933b3b18d4a)))) (.fork (.fork (.fork
      (.fork (.leaf 0x3a64e97) (.leaf 0x177d58514844094a21)) (.leaf 0x2f5d5295487)) (.fork (.fork
      (.leaf 0x30df293ca2d) (.leaf 0x2f595e95487)) (.leaf 0xc9430d4bd611af))) (.fork (.fork (.fork
      (.leaf 0x5ead7a5) (.leaf
      (words [0xf9347cc7d2c0cacb, 0xd3184c591b9405cd, 0xe1d63e584560352b, 0xcbd9ef5d5e5d7885,
      0x326ec386f6]))) (.leaf 0x30cfbd4ef49)) (.fork (.leaf 0x161b3abcdf1)
      (.leaf 0x325452693233aa8d2e))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x347cd19)
      (.leaf 0xea13494a2d)) (.leaf 0x17974c8526d)) (.fork (.fork (.leaf 0x131f28dc965)
      (.leaf 0xd57b3e4cf83270c9b96345894eaf3544c73)) (.leaf 0x3ab0ea23a60dcd))) (.fork (.fork
      (.fork (.leaf 0x52b94ac) (.leaf 0x5ea97a85e917a2)) (.leaf 0x30d55e7d789)) (.fork
      (.leaf 0x178d34a4c7f) (.leaf 0x356ad5814af2f18a4a)))) (.fork (.fork (.fork (.fork
      (.leaf 0x409d025) (.leaf 0x131f2ecca37)) (.leaf 0x2f495835603)) (.fork (.fork
      (.leaf 0x16172eccaf5) (.leaf 0x2f47)) (.leaf 0x5e9979c4f9926b37d8c7a))) (.fork (.fork (.fork
      (.leaf 0x3276c9d3272c9c326e) (.leaf 0x46e4df92f14acc)) (.leaf 0x33e5c3b70d9)) (.fork
      (.leaf 0x325b40fd025) (.leaf 0xcf951c546c504940d5017))))))

/-- A part of `db8_52`. -/
def db8_52_23 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x2938a4c2928a48)
      (.leaf 0xc963256c94977e588961c585d1b12f04a3e)) (.leaf 0xc37d1b5)) (.fork (.fork
      (.leaf 0x2f6f) (.leaf 0xbbf)) (.leaf 0xdf837b8947))) (.fork (.fork (.fork (.leaf 0x46e51b7)
      (.leaf 0x163e472904e)) (.leaf 0x30df58b560b)) (.fork (.fork (.leaf 0x30df2f14ba9)
      (.leaf 0xa23)) (.leaf 0xc97b254526931d3aa8d2e)))) (.fork (.fork (.fork (.fork
      (.leaf 0x37c4deb) (.leaf 0xbd4d77d585149e52113224c30a21)) (.leaf 0x160b523d3db)) (.fork
      (.fork (.leaf 0x2f67292ca23) (.leaf 0xbd6562e5819486)) (.leaf 0x161658316024394af4))) (.fork
      (.fork (.fork (.leaf 0x178c5e297885e19784) (.leaf 0x160752511b9)) (.leaf 0x32775efd797))
      (.fork (.leaf 0x4c84eaf) (.leaf 0x5e8926d))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x3198c64) (.leaf 0x5ee17ae49a0afc)) (.leaf 0x5875265)) (.fork (.fork
      (.leaf 0x40cca45) (.leaf 0x33d95df1484)) (.leaf 0x17ae58c91be4108a55))) (.fork (.fork (.fork
      (.leaf 0x525548f) (.leaf 0x3253582960752611b940a8a21)) (.leaf 0x2f655e9577d)) (.fork
      (.leaf 0x1637353cc73) (.leaf 0xc3d30ea52553122e98a2a)))) (.fork (.fork (.fork (.fork
      (.leaf 0x3dc8f70) (.leaf 0xbd9d48a521930c3a88143)) (.leaf 0x325b52b549b)) (.fork (.fork
      (.leaf 0x46e4bc9) (.leaf 0xbd6502b)) (.leaf 0x162c588925f37b8c72))) (.fork (.fork (.fork
      (.leaf 0x30fac3e30f6c3d30f2) (.leaf 0xc96d7a258551b92bf8afc)) (.leaf 0x325bc37f0cd)) (.fork
      (.leaf 0x30dd40d5021) (.leaf 0xc3ad78852551be4109021)))))) (.fork (.fork (.fork (.fork (.fork
      (.fork (.leaf 0x2e78b9c) (.leaf 0x5df56155264a21)) (.leaf 0xc98d1b9)) (.fork (.fork
      (.leaf 0xac12514931) (.leaf 0xa49)) (.leaf 0x179058514984090a35))) (.fork (.fork (.fork
      (.leaf 0x4c613164c51312) (.leaf 0x5e19607525148a46e4a21)) (.leaf 0x325b58a561b)) (.fork
      (.fork (.leaf 0x4c34d1f) (.leaf 0x1614)) (.leaf 0xed63b30de3)))) (.fork (.fork (.fork (.fork
      (.leaf 0x3a94ea3) (.leaf 0x58b9624499126237c0c74)) (.leaf 0x30d5528d491)) (.fork (.fork
      (.leaf 0xd232e9cab7) (.leaf 0xbd657ab5e59634585549e)) (.leaf 0xa4e2910963))) (.fork (.fork
      (.fork (.leaf 0xbd7ef5d) (.leaf 0x2f5d526d49852411b9)) (.leaf 0x30dfbd96f49)) (.fork
      (.leaf 0x30e33afcea1) (.leaf 0x5ec13e749a8afe))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x34a4d25) (.leaf 0x585960c5808af4)) (.leaf 0xc355313)) (.fork (.fork
      (.leaf 0x5e3ca35) (.leaf 0xd5a73e4cf8326ec9757a55e556345894eaf34ccc73))
      (.leaf 0x102640710123d2cacc))) (.fork (.fork (.fork (.leaf 0x161a58616165851612)
      (.leaf 0xcfa33e6cf933e0)) (.leaf 0x30df5ead78b)) (.fork (.leaf 0x30e3350cd25)
      (.leaf 0x162a52b91b640e8a4f)))) (.fork (.fork (.fork (.fork (.leaf 0x40f503b)
      (.leaf 0x2f7abdc2f5d52153172ec4a22)) (.leaf 0x2f595885607)) (.fork (.fork
      (.leaf 0x17912ec4afd) (.leaf 0x148a)) (.leaf 0xbd92f5a521130b3a50d18))) (.fork (.fork (.fork
      (.leaf 0x1601) (.leaf 0x11b937e4bc5)) (.leaf 0x33edc9c7253)) (.fork (.leaf 0xbd651b1)
      (.leaf 0x5e316105251020))))))

/-- A part of `db8_52`. -/
def db8_52_24 : Bank ℕ :=
  .fork db8_52_22 db8_52_23

/-- A part of `db8_52`. -/
def db8_52_25 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x28d8a34) (.leaf 0x177d527d48f4c34b03))
      (.leaf 0xc3551b1)) (.fork (.fork (.leaf 0x17bb) (.leaf 0x11ae)) (.leaf 0xc7c31c893d))) (.fork
      (.fork (.fork (.leaf 0x46c51af) (.leaf 0x2f6552151b9)) (.leaf 0x30d55885611)) (.fork (.fork
      (.leaf 0x30cd2ec4ba7) (.leaf 0x2f51)) (.leaf 0x30dec351317)))) (.fork (.fork (.fork (.fork
      (.leaf 0x356cd57) (.leaf 0x5e4577d585149f5210a21)) (.leaf 0xc95d323)) (.fork (.fork
      (.leaf 0x2f59290ca21) (.leaf 0x5dfd6295819486)) (.leaf 0x16145829600438caf2))) (.fork (.fork
      (.fork (.leaf 0x17825e0177e5df177a) (.leaf 0x160746e4a21)) (.leaf 0x325b5ea5797)) (.fork
      (.leaf 0x4c5cea3) (.leaf 0x30e2bd991bb2f18a4a))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x2f68bd8) (.leaf 0xeae3a90e9a)) (.leaf 0x16074c3d265)) (.fork (.fork
      (.leaf 0xea128b4947) (.leaf 0x103e)) (.leaf 0x5e9162852b11b440e0a4f))) (.fork (.fork (.fork
      (.leaf 0x522d485) (.leaf 0x325b526148b)) (.leaf 0x2f595e8577d)) (.fork (.leaf 0x1611349cc73)
      (.leaf 0x17ba5ec13e749a8afe)))) (.fork (.fork (.fork (.fork (.leaf 0x3b5ced3) (.leaf 0x2f69))
      (.leaf 0xc3e5495)) (.fork (.fork (.leaf 0xed32f6cac3) (.leaf 0x2f595e59615))
      (.leaf 0x11b846b90cf))) (.fork (.fork (.fork (.leaf 0xc3770d9) (.leaf 0x5e096065229016))
      (.leaf 0x3561bdc6f67)) (.fork (.leaf 0x2f754125017) (.leaf 0x102a4081016)))))) (.fork (.fork
      (.fork (.fork (.fork (.fork (.leaf 0x2be4af5) (.leaf 0x5e5961a527902a)) (.leaf 0xc96d1b7))
      (.fork (.fork (.leaf 0x33e3) (.leaf 0x11b7)) (.leaf 0x178c58414944080a2b))) (.fork (.fork
      (.fork (.leaf 0x49bd26b) (.leaf 0xc37af5c52511b9)) (.leaf 0x325b58b5615)) (.fork (.fork
      (.leaf 0x104f355cc49) (.leaf 0x1787)) (.leaf 0xd5a3540c65)))) (.fork (.fork (.fork (.fork
      (.leaf 0x3a8ce9f) (.leaf 0x14844040a21)) (.leaf 0xbdb5485)) (.fork (.fork
      (.leaf 0x325d2924a35) (.leaf 0xbd65487)) (.leaf 0xc9730e0bd911bb2f10a48))) (.fork (.fork
      (.fork (.leaf 0xbd22f46) (.leaf 0x30e1bd9ef4746e4a2b)) (.leaf 0x30d9bd76f49)) (.fork
      (.leaf 0x178d3a94dfb) (.leaf 0xcfb93473b48d56))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x34a0d263490d22) (.leaf 0x177e523d4874c5d30c40a8a4528b4a21)) (.leaf 0xbd6530f))
      (.fork (.fork (.leaf 0x58b4a4f) (.leaf 0xbd4cbb32e74a37)) (.leaf 0x102440690103d24aca)))
      (.fork (.fork (.fork (.leaf 0x1610583960c5829608) (.leaf 0xbdd2f72bdc2f6c))
      (.leaf 0x30df5ea5787)) (.fork (.leaf 0x17bd356cc7d) (.leaf 0x585949a4098a35)))) (.fork (.fork
      (.fork (.fork (.leaf 0x40d5031) (.leaf 0x31f0c72)) (.leaf 0x2f5d5885603)) (.fork (.fork
      (.leaf 0x162f2f2caf9) (.leaf 0x1485)) (.leaf 0x5e9179a4f9126f37d0c78))) (.fork (.fork (.fork
      (.leaf 0xd58755f) (.leaf 0xc961782585d499522948852111b9)) (.leaf 0x356fc3e70df)) (.fork
      (.leaf 0x326b4125029) (.leaf 0x16165269026))))))

/-- A part of `db8_52`. -/
def db8_52_26 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x2978a5c) (.leaf 0x30d44c311bb))
      (.leaf 0xc3951bb)) (.fork (.fork (.leaf 0xc37c143) (.leaf 0x30db))
      (.leaf 0x177c58014844040a21))) (.fork (.fork (.fork (.leaf 0x47151bf)
      (.leaf 0x413cd572f6cacb)) (.leaf 0x30df58bd60d)) (.fork (.fork (.leaf 0x325b2f2cbb1)
      (.leaf 0x177e)) (.leaf 0xc98b258527931f3ab8d32)))) (.fork (.fork (.fork (.fork
      (.leaf 0x37e4df7) (.leaf 0x177d58514844094a4e2920a21)) (.leaf 0x5edd3e7)) (.fork (.fork
      (.leaf 0x30d52914a2d) (.leaf 0x1606)) (.leaf 0x17965e3178243b4b02))) (.fork (.fork (.fork
      (.leaf 0x17965e517925e4178e) (.leaf 0x581d1b9)) (.leaf 0x35695ee57a5)) (.fork
      (.leaf 0x14ad3af4de1) (.leaf 0x2f64521130f3a50d18))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x31fcc79) (.leaf 0xbd7148b521130e3a58e943468d18)) (.leaf 0x17854c5d26b)) (.fork
      (.fork (.leaf 0x46bca45) (.leaf 0x2f595819484)) (.leaf 0x34c0d263470c51))) (.fork (.fork
      (.fork (.leaf 0x527d499) (.leaf 0x163858d9634)) (.leaf 0x30d55e7d787)) (.fork
      (.leaf 0x17833474c7d) (.leaf 0x33eecf914a52ef0a40)))) (.fork (.fork (.fork (.fork
      (.leaf 0x407501b) (.leaf 0xc97149f3ab4d31)) (.leaf 0xc9d549f)) (.fork (.fork
      (.leaf 0x13472f6cae1) (.leaf 0x2f5c)) (.leaf 0x58a161e4f6926537a8c6e))) (.fork (.fork (.fork
      (.leaf 0xc967255) (.leaf 0x30df5ef17ab5e8177f52611b9405cd283498c7d)) (.leaf 0x33dbc3870d5))
      (.fork (.leaf 0x30e740fd021) (.leaf 0x5e1960a523901a)))))) (.fork (.fork (.fork (.fork (.fork
      (.fork (.leaf 0x2ef4bbb) (.leaf 0xafe2bd0acc)) (.leaf 0x356d473d1b9)) (.fork (.fork
      (.leaf 0xba728ac931) (.leaf 0x17a3)) (.leaf 0x1792585949a4098a37))) (.fork (.fork (.fork
      (.leaf 0x4c8d321) (.leaf 0x1786581d49446e4a21)) (.leaf 0x33db58a561d)) (.fork (.fork
      (.leaf 0x4c64d27) (.leaf 0x162e)) (.leaf 0x11ce47110db)))) (.fork (.fork (.fork (.fork
      (.leaf 0x3abceab) (.leaf 0x30e0c35948e4c613163a78d22)) (.leaf 0x30df52b5491)) (.fork (.fork
      (.leaf 0xd572f6cab9) (.leaf 0x2f595ead60b)) (.leaf 0xbca2f00adf))) (.fork (.fork (.fork
      (.leaf 0xbdaef65) (.leaf 0x33e5bdb2f5d58e162158195fe)) (.leaf 0x325bbd9ef51)) (.fork
      (.leaf 0x13e73dccf5f) (.leaf 0xd5814af2f18a4a))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x34c4d2f) (.leaf 0xbd2548a52113234c80ea2)) (.leaf 0xc37d313)) (.fork (.fork
      (.leaf 0x5ea4a4f) (.leaf 0x162b5819484)) (.leaf 0x4c813164c310d1))) (.fork (.fork (.fork
      (.leaf 0x16245889620587961c) (.leaf 0x582960752611b940a8a21)) (.leaf 0x30fb5efd78d)) (.fork
      (.leaf 0x10433b1cdc3) (.leaf 0x58f91ca4138a5f)))) (.fork (.fork (.fork (.fork
      (.leaf 0x4125045) (.leaf 0x33e5bd7563958196055214a22)) (.leaf 0x2f6758ad603)) (.fork (.fork
      (.leaf 0x17ab2f2cb03) (.leaf 0x148e)) (.leaf 0xbd92f5a521130f3a50d18))) (.fork (.fork (.fork
      (.leaf 0x161f) (.leaf 0x46e4def)) (.leaf 0x2bf0af22b28931)) (.fork (.leaf 0xbda51b9)
      (.leaf 0x2c08af8))))))

/-- A part of `db8_52`. -/
def db8_52_27 : Bank ℕ :=
  .fork db8_52_25 db8_52_26

/-- A part of `db8_52`. -/
def db8_52_28 : Bank ℕ :=
  .fork db8_52_24 db8_52_27

/-- A part of `db8_52`. -/
def db8_52_29 : Bank ℕ :=
  .fork db8_52_21 db8_52_28

/-- A part of `db8_52`. -/
def db8_52_30 : Bank ℕ :=
  .fork db8_52_14 db8_52_29

/-- The clauses of the refutation of the board 8_52. -/
def db8_52 : Bank ℕ :=
  db8_52_30

end RACatalog.S4N0.RA2997
