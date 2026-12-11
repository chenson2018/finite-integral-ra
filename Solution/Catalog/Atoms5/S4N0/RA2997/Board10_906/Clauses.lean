/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Theory.Bounded2997

/-!
# The board 10_906 of $2997_{3013}$

The board of the chart 906 of the far graphs on 10 vertices, and the clauses of its refutation
(`Solution.Theory.Bounded`): clause `i` is `clauseOf 14 (db10_906.read i)`.
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S4N0.RA2997

open Cslib.RelationAlgebra Bounded

/-- The board 10_906. -/
def board10_906 : Board :=
  ⟨38,
    (words [0x842108410842101, 0x4411044308828421, 0x822088220882218, 0x5ad6b5ad6110820a,
        0xf7bdef7bdef7ad6b, 0x8f7bdef7bdef7bde, 0xd6b5ad6b58841044, 0xbdef7bdef7bdeb5a,
        0x23def7bdef7bdef7, 0xb5ad6b5ad6208222, 0xef7bdef7bdef7ad6, 0x88f7bdef7bdef7bd,
        0xad6b5ad6b5841110, 0x7bdef7bdef7bdeb5, 0x123def7bdef7bdef, 0x6b5ad6b5ad608884,
        0xdef7bdef7bdef7ad, 0xad0f7bdef7bdef7b, 0x1906320c6306d6b5, 0x318def7bdef79084,
        0x6b40c6f78c6f7bde, 0xc63210631826b5ad, 0xbdef7bdef2108f78, 0x5ad0f7bdef78c631,
        0x420c6418c131ad6b, 0x6f7bdef211ef7bde, 0xd6b40c631bdef78c, 0x8c8420c6098c6b5a,
        0x7bdef211ef7bdef7, 0xb5ad0f78c6318c6f, 0x6320c6304c6322d6, 0xde4211ef7bdef78c,
        0xad6b43de31bdef7b, 0x78c64182632106b5, 0x423def7bc6318c6f, 0x6b5ad0f7bde31bde,
        0xde418c13190641ad, 0x3def7bc637bc631b, 0x5ad6b40c6f7bde42, 0x318c609906418c8b,
        0xe31bdef18def7bde, 0xd6b5ad0f7bde423d, 0xbde304c63210831a, 0x7bde318c6318def7,
        0xb5ad6b43de423def, 0xe31826320c6320c8, 0xc6f7bdef7bc637bd, 0x3def7bc2423def78,
        0xfcc1378def1bdef2, 0xffffffffffffffff, 0x8f7bdef13fffffff, 0xff098de37bc6f7bc,
        0xffffffffffffffff, 0x7bdef7bc2fffffff, 0x307fff7bc637bde4, 0xffffffffffffffe6,
        0x1ef7bdef1bffffff, 0x826fffdef18def79, 0xfffffffffffffff9, 0x47bdef7bc4ffffff,
        0x131bfff7bc637bde, 0xfffffffffffffffe, 0x3def7bdef0bfffff, 0xffffffcc6f78def2,
        0xfffffffffffffe60, 0x8f7bdef7bc4fffff, 0xdffffff31bde37bc, 0xffffffffffffff84,
        0x7bdef7bdef0bffff, 0xffffffffc631bde4, 0xffffffffffff983f, 0x1ef7bdef7bc4ffff,
        0xfffffffff18c6f79, 0xffffffffffffe137, 0xf7bc6f7bdef0bfff, 0xfffffffffc6f7bc8,
        0xfffffffffcc60fff, 0x3def1bdef7bc6fff, 0xffffffffff1bdef2, 0xffffffffff304dff,
        0x8f7bc6f7bdef13ff, 0xffffffffffc6f7bc, 0xffffffffffc2637f, 0x7bc637bdef7bc2ff,
        0xfffffffffff78de4, 0xffffffffcc1fffff, 0x1ef18def7bdef13f, 0xfffffffffffde379,
        0xfffffffff09bffff, 0xf78de37bdef7bc2f, 0xfffffffffff37bc8, 0xfffffff307ffffff,
        0x3de378def7bdef13, 0xfffffffffffcdef2, 0xfffffffc26ffffff, 0xe378def1bdef7bc2,
        0xfffffffffffff791, 0x3ffffcc1ffffffff, 0x78de37bc6f7bdef1, 0xfffffffffffffde4,
        0x2fffff09bfffffff, 0xdef18c6f7bdef7bc, 0xffffffffffffff23, 0x13ff307fffffffff,
        0xf7bc631bdef7bdef, 0xffffffffffffffc8, 0xc2ffc26fffffffff, 0xbc6f7bc6f1bdef7b,
        0xffffffffffffff47, 0xf10c1fffffffffff, 0xef1bdef1bc6f7bde, 0xffffffffffffffd1,
        0x9bffffffffff]),
    (words [0x0, 0xf8000000000000, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
        0x0, 0x0, 0x0, 0x0, 0xe9000000000000, 0x0, 0x0, 0x1c1800000000000, 0x0, 0x0,
        0x183200000000000, 0x0, 0x0, 0x180700000000000, 0x0, 0x0, 0x380101000000000, 0x0, 0x0,
        0x300021800000000, 0x0, 0x0, 0x300020a00000000, 0x0, 0x0, 0x300000a40000000, 0x0, 0x0,
        0x3000001c0000000, 0x0, 0x0, 0x300000114000000])⟩

/-- A part of `db10_906`. -/
def db10_906_0 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x3080c0) (.leaf 0xb482cf8ab7)) (.fork
      (.leaf 0x1c0d29049a3) (.leaf 0x268c931))) (.fork (.fork (.leaf 0x1c147049c107039c0c)
      (.leaf 0x24f65289326)) (.fork (.leaf 0x867ce41) (.leaf 0xfa8)))) (.fork (.fork (.fork
      (.leaf 0x46c51ad) (.leaf 0xbca2f00af3)) (.fork (.leaf 0x7624bbb) (.leaf 0x159726dc933)))
      (.fork (.fork (.leaf 0x219d) (.leaf 0x158c5608f922bd4acd2688933)) (.fork
      (.leaf 0x1d8d6465883) (.leaf 0x18ab))))) (.fork (.fork (.fork (.fork (.leaf 0x2b30aca)
      (.leaf 0x24f68de94a24c98eb3)) (.fork (.leaf 0x46ecbc9) (.leaf 0x560c9a3))) (.fork (.fork
      (.leaf 0x19f1) (.leaf 0x6831a0a6819a04)) (.fork (.leaf 0x187f5635571) (.leaf 0xa41)))) (.fork
      (.fork (.fork (.leaf 0x563d58d) (.leaf 0x68109b7)) (.fork (.leaf 0x18af333cc89)
      (.leaf 0xbcb))) (.fork (.fork (.leaf 0x3ea49b7) (.leaf 0x158c3e48acb2688933)) (.fork
      (.leaf 0x157a55c0979) (.leaf 0xe37)))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x2910a422900a3e) (.leaf 0x220882317a446d0d41)) (.fork (.leaf 0x1d93292c9ad)
      (.leaf 0x565cf922b2c931))) (.fork (.fork (.leaf 0x93e64f7) (.leaf 0x2938a44)) (.fork
      (.leaf 0x565cfa9) (.leaf 0x1575)))) (.fork (.fork (.fork (.leaf 0x4f713da)
      (.leaf 0x14b252a13db)) (.fork (.leaf 0x7c3cbcb) (.leaf 0x1597))) (.fork (.fork
      (.leaf 0x3e4c9a3) (.leaf 0x3e4cacd24cc0c1)) (.fork (.leaf 0x24f787fe19b) (.leaf 0xc88)))))
      (.fork (.fork (.fork (.fork (.leaf 0x3508d40) (.leaf 0xa4828f8977251093a)) (.fork
      (.leaf 0x67ecb17) (.leaf 0xc1))) (.fork (.fork (.leaf 0x1c17) (.leaf 0x3900e36)) (.fork
      (.leaf 0x1a0d566557b) (.leaf 0x14a8)))) (.fork (.fork (.fork (.leaf 0x189a62618966251892)
      (.leaf 0x8e194ae4cc8ebf)) (.fork (.leaf 0x55bce05) (.leaf 0x132c))) (.fork (.fork
      (.leaf 0x62149af) (.leaf 0xbc42ee8aca2b00ab6)) (.fork (.leaf 0x3e98f9c3e48acb)
      (.leaf 0xb5c))))))

/-- A part of `db10_906`. -/
def db10_906_1 : Bank ℕ :=
  .fork db10_906_0 (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x2518944)
      (.leaf 0x21fe820979a46a8d37)) (.fork (.leaf 0x1d8929049ad) (.leaf 0x565cacd24c40c1))) (.fork
      (.fork (.leaf 0x823e08d) (.leaf 0x940238452b1330)) (.fork (.leaf 0x5634f9d) (.leaf 0xa4f))))
      (.fork (.fork (.fork (.leaf 0x4cb5327) (.leaf 0x11ba46c10e3)) (.fork (.leaf 0x764cbc7)
      (.leaf 0xfa63e70f92))) (.fork (.fork (.leaf 0xab924f4933) (.leaf 0x15985639584)) (.fork
      (.leaf 0x22096a75a1b) (.leaf 0x2084))))) (.fork (.fork (.fork (.fork (.leaf 0x2f2cbc5)
      (.leaf 0x25008e114ac4cc0ebd)) (.fork (.leaf 0x61fcb0d) (.leaf 0x56300c1))) (.fork (.fork
      (.leaf 0x1a31) (.leaf 0x7051c127041c0c)) (.fork (.leaf 0x19fb563557b) (.leaf 0x17ab))))
      (.fork (.fork (.fork (.leaf 0x5ead7a5) (.leaf 0x82397a646d8d43)) (.fork (.leaf 0x804cccf)
      (.leaf 0x1c13))) (.fork (.fork (.leaf 0x5eaca4d)
      (.leaf 0x238780620126a75a1e68617a65e911b646d0d412d4cb17)) (.fork (.leaf 0x26d89ac2688931)
      (.leaf 0xb48)))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x293ca49) (.leaf 0xb5c2d48ac1))
      (.fork (.leaf 0x1f0f293c9b7) (.leaf 0x560c931))) (.fork (.fork (.leaf 0x1889)
      (.leaf 0x61f187a61e1874)) (.fork (.leaf 0x1875560d571) (.leaf 0xa4c)))) (.fork (.fork (.fork
      (.leaf 0x52cd4af) (.leaf 0x1c167031583)) (.fork (.leaf 0x55bcc89) (.leaf 0xf9f))) (.fork
      (.fork (.leaf 0x3e749af) (.leaf 0x15972b2c9a3)) (.fork (.leaf 0xc92322093d) (.leaf 0xe04)))))
      (.fork (.fork (.fork (.fork (.leaf 0x3e7cf9d) (.leaf 0xa4a2900979251893c)) (.fork
      (.leaf 0x1aa32f2cb17) (.leaf 0x9a3))) (.fork (.fork (.leaf 0x1f05) (.leaf 0x94014b34cc9330))
      (.fork (.leaf 0x763d58f) (.leaf 0x237c)))) (.fork (.fork (.fork (.leaf 0x1a206879a1c6869a18)
      (.leaf 0x4cd932c)) (.fork (.leaf 0x62b4e05) (.leaf 0x1329))) (.fork (.fork (.leaf 0x682c9b9)
      (.leaf 0x1583268c93d)) (.leaf 0x565958c5608af3))))))

/-- A part of `db10_906`. -/
def db10_906_2 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x24f093a) (.leaf 0xe4038d8c3d)) (.fork
      (.leaf 0x1c1529149a5) (.leaf 0x15832b34931))) (.fork (.fork (.leaf 0x1f167c51f127c41f0e)
      (.leaf 0x237c52a53284c98eb5)) (.fork (.leaf 0x560cf95) (.leaf 0x9ac)))) (.fork (.fork (.fork
      (.leaf 0x46ed1b7) (.leaf 0xbc82ef8af5)) (.fork (.leaf 0x763cbc1) (.leaf 0x5630933))) (.fork
      (.fork (.leaf 0x237b) (.leaf 0xfa73e50acd2688933)) (.fork (.leaf 0x237d64658ab)
      (.leaf 0x2201))))) (.fork (.fork (.fork (.fork (.leaf 0x2bd0af2)
      (.leaf 0x24f68de94a24c98eb5)) (.fork (.leaf 0x4cdcbc9) (.leaf 0x560c0c1))) (.fork (.fork
      (.leaf 0x1a09) (.leaf 0x68d1a3268b9a2c)) (.fork (.leaf 0x19fb5635575) (.leaf 0x191b))))
      (.fork (.fork (.fork (.leaf 0x5e8579b) (.leaf 0x87f979a46a8d39)) (.fork (.leaf 0x687cc93)
      (.leaf 0xbc8))) (.fork (.fork (.leaf 0x52cca4d) (.leaf 0x1d8967e958d2adc9ad251493d)) (.fork
      (.leaf 0x19fa61f89ad) (.leaf 0x18ae)))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x2914a41) (.leaf 0x220882317a446d0d43)) (.fork (.leaf 0x1f0f29249b7)
      (.leaf 0x565c93d24c40c1))) (.fork (.fork (.leaf 0x61fc0c3) (.leaf 0x5ea97a0)) (.fork
      (.leaf 0x1875560d56b) (.leaf 0x157b)))) (.fork (.fork (.fork (.leaf 0x52a54a5)
      (.leaf 0x17aa5e81561)) (.fork (.leaf 0x201b2d4cb3f) (.leaf 0x158f))) (.fork (.fork
      (.leaf 0x3e549a3) (.leaf 0x238780620126a75a1e68617a65e911b646d0b532c5cab7)) (.fork
      (.leaf 0xb162c30933) (.leaf 0x1893))))) (.fork (.fork (.fork (.fork (.leaf 0x3af8ebc)
      (.leaf 0xa4e2910977)) (.fork (.leaf 0x1a212d24b17) (.leaf 0x187f))) (.fork (.fork
      (.leaf 0x76240c3) (.leaf 0x21fe5e691aa)) (.fork (.leaf 0x6a8557b) (.leaf 0x1918)))) (.fork
      (.fork (.fork (.leaf 0x191c64699186459914) (.leaf 0x7c39597)) (.fork (.leaf 0x189b38dce05)
      (.leaf 0x11ad))) (.fork (.fork (.leaf 0x646ca45) (.leaf 0x2920a3e251093a)) (.fork
      (.leaf 0x3e98f9c3e48acd) (.leaf 0x0))))))

/-- A part of `db10_906`. -/
def db10_906_3 : Bank ℕ :=
  .fork db10_906_2 (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x26bc9ad)
      (.leaf 0x21fe820979a46a8d39)) (.fork (.leaf 0x1d9129149af) (.leaf 0x2b3493d24c40c1))) (.fork
      (.fork (.leaf 0x88061ff) (.leaf 0x55e9570)) (.fork (.leaf 0x563cf9d) (.leaf 0xa49)))) (.fork
      (.fork (.fork (.leaf 0x4cdd331) (.leaf 0x13364cb125f)) (.fork (.leaf 0x7c3cbc5)
      (.leaf 0x930))) (.fork (.fork (.leaf 0xac3251c933) (.leaf 0x15973e4cacd24cc0c1)) (.fork
      (.leaf 0x1d897035b7b) (.leaf 0x93c))))) (.fork (.fork (.fork (.fork (.leaf 0x30f8c3c)
      (.leaf 0x25008e114ac4cc0ebf)) (.fork (.leaf 0x18af2d4cb0d) (.leaf 0x26b40c1))) (.fork (.fork
      (.leaf 0x6de40c1) (.leaf 0x806a018805a012)) (.fork (.leaf 0x1a05565d577) (.leaf 0xc93))))
      (.fork (.fork (.fork (.leaf 0x187c61e987861d9874) (.leaf 0x93d94a24c98eb5)) (.fork
      (.leaf 0x8664cd9) (.leaf 0x1337))) (.fork (.fork (.leaf 0x61ec9a5)
      (.leaf 0xacd268893c24cc0c1)) (.fork (.leaf 0x26d89ac2688933) (.leaf 0x2199)))))) (.fork
      (.fork (.fork (.fork (.fork (.leaf 0x2ae0ab6) (.leaf 0xcd83338c3d)) (.fork
      (.leaf 0xc3d2b04ab7) (.leaf 0x159724c40c1))) (.fork (.fork (.leaf 0x18a9)
      (.leaf 0x62b98ac62a98a6)) (.fork (.leaf 0x187f563556b) (.leaf 0x1578)))) (.fork (.fork (.fork
      (.leaf 0x55c156e55b156a) (.leaf 0x1f0e7c11597)) (.fork (.leaf 0x624cc89) (.leaf 0xbc5)))
      (.fork (.fork (.leaf 0x3e9c9b7) (.leaf 0x3e50f922b2c9ad)) (.fork (.leaf 0xe0e3810947)
      (.leaf 0x18a7))))) (.fork (.fork (.fork (.fork (.leaf 0x43910e2)
      (.leaf 0x2f10bba2bccaca2b00ab6)) (.fork (.leaf 0x7034bc1)
      (.leaf 0x86698aa6258e0e3248b0d2920a3e24f4933))) (.fork (.fork (.leaf 0x2015)
      (.leaf 0x5634f943e48acd)) (.fork (.leaf 0x7c55599) (.leaf 0x179d)))) (.fork (.fork (.fork
      (.leaf 0x1aa26a81a9e6a71a9a) (.leaf 0x2f00bbe)) (.fork (.leaf 0x68cce0f) (.leaf 0xf92)))
      (.fork (.fork (.leaf 0x6a84a4f) (.leaf 0x1583268c93c)) (.leaf 0x565958c5608af5))))))

/-- A part of `db10_906`. -/
def db10_906_4 : Bank ℕ :=
  .fork db10_906_1 db10_906_3

/-- A part of `db10_906`. -/
def db10_906_5 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x24c8930) (.leaf 0xb482cf8ab9)) (.fork
      (.leaf 0x1c0d29149a3) (.leaf 0x3e9cf942b34931))) (.fork (.fork (.leaf 0x1d907639d8c7629d88)
      (.leaf 0x46e91b0)) (.fork (.leaf 0x560cf93) (.leaf 0x9b7)))) (.fork (.fork (.fork
      (.leaf 0x46ed1b5) (.leaf 0x2f10bba2bd4aca2b00ab6)) (.fork (.leaf 0x7624bc1)
      (.leaf 0xfa83e78f94))) (.fork (.fork (.leaf 0x220b) (.leaf 0x56315823e48acd2688933)) (.fork
      (.leaf 0x20856465897) (.leaf 0x21fe))))) (.fork (.fork (.fork (.fork (.leaf 0x2b34acb)
      (.leaf 0x24f88df14a44ca0eb3)) (.fork (.leaf 0x4cb4bbf) (.leaf 0x5630f922688933))) (.fork
      (.fork (.leaf 0x67ec0c1) (.leaf 0x6881a1e6869a18)) (.fork (.leaf 0x1887563d571)
      (.leaf 0x1915)))) (.fork (.fork (.fork (.leaf 0x5665597) (.leaf 0x87f979a46a8d37)) (.fork
      (.leaf 0x6864c93) (.leaf 0xbc0))) (.fork (.fork (.leaf 0x52a4a43)
      (.leaf 0x158c2b2c9a224cc0c1)) (.fork (.leaf 0x19f061d09a3) (.leaf 0xb3f)))))) (.fork (.fork
      (.fork (.fork (.fork (.leaf 0x2914a3f) (.leaf 0x220a82397a646d8d41)) (.fork
      (.leaf 0x1d93293c9ad) (.leaf 0x3e4893d24c40c1))) (.fork (.fork (.leaf 0x1877)
      (.leaf 0x3360cce)) (.fork (.leaf 0x5664fa7) (.leaf 0x1577)))) (.fork (.fork (.fork
      (.leaf 0x52a54a3) (.leaf 0x14b252a13dd)) (.fork (.leaf 0x7c54bcb) (.leaf 0x158c))) (.fork
      (.fork (.leaf 0x3e4c9a5) (.leaf 0x8e1e0188049a9d6879a185e997a446d91b43504b532c5cab7)) (.fork
      (.leaf 0xb162c30931) (.leaf 0x944))))) (.fork (.fork (.fork (.fork (.leaf 0x3ad0eb2)
      (.leaf 0xa4a2900977251893c)) (.fork (.leaf 0x6814b17) (.leaf 0xc2))) (.fork (.fork
      (.leaf 0x762c0c1) (.leaf 0x21a08668cd9)) (.fork (.leaf 0x6a6d57b) (.leaf 0x17a0)))) (.fork
      (.fork (.fork (.leaf 0x18ae62b18aa62a18a6) (.leaf 0x7031583)) (.fork (.leaf 0x55e4e0f)
      (.leaf 0x11ab))) (.fork (.fork (.leaf 0x6454a45) (.leaf 0xacd268c94524f4931)) (.fork
      (.leaf 0x3ea0f9e3e50acb) (.leaf 0x21a0))))))

/-- A part of `db10_906`. -/
def db10_906_6 : Bank ℕ :=
  .fork db10_906_5 (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x25e0976)
      (.leaf 0x2200821179c46b0d37)) (.fork (.leaf 0x1d8929149ad)
      (.leaf 0x1d8967e958d2b289ad24f4931))) (.fork (.fork (.leaf 0x21a0867a19c866a198)
      (.leaf 0x2d70b52)) (.fork (.leaf 0x5634f9f) (.leaf 0xa4b)))) (.fork (.fork (.fork
      (.leaf 0x4cb5329) (.leaf 0x11ba46c10e5)) (.fork (.leaf 0x764cbcb) (.leaf 0x933))) (.fork
      (.fork (.leaf 0xac12514931) (.leaf 0x158d3e4cacd24cc0c1)) (.fork (.leaf 0x25016a75a2f)
      (.leaf 0x1897))))) (.fork (.fork (.fork (.fork (.leaf 0x2f2cbc9)
      (.leaf 0x25028e194ae4cc8ebd)) (.fork (.leaf 0x189b2cfcb0d) (.leaf 0xf922b340c1))) (.fork
      (.fork (.leaf 0x1a9f) (.leaf 0x7c59f147c41f0e)) (.fork (.leaf 0x1a05565d575)
      (.leaf 0x191d)))) (.fork (.fork (.fork (.leaf 0x5ead7a7) (.leaf 0x93d94a24c98eb3)) (.fork
      (.leaf 0x8064ccf) (.leaf 0x11bb))) (.fork (.fork (.leaf 0x61d49a5)
      (.leaf 0x8e1e0188049a9d6879a185e997a446d91b42d4cb17)) (.fork (.leaf 0x26e09ae2690931)
      (.leaf 0xb53)))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x293ca4b) (.leaf 0xb5c2d48ac3))
      (.fork (.leaf 0x1f17293c9b9) (.leaf 0xacd24c40c1))) (.fork (.fork (.leaf 0x1895)
      (.leaf 0x62698986259892)) (.fork (.leaf 0x187d5615571) (.leaf 0xb0c)))) (.fork (.fork (.fork
      (.leaf 0x5589560) (.leaf 0x1d92762158d)) (.fork (.leaf 0x55e4c93) (.leaf 0x1d92))) (.fork
      (.fork (.leaf 0x3e7c9ad) (.leaf 0x15832adc9a3251493d)) (.fork (.leaf 0xe0e3810945)
      (.leaf 0x189a))))) (.fork (.fork (.fork (.fork (.leaf 0x3ea4fa7) (.leaf 0xa4e2910979)) (.fork
      (.leaf 0x7034bbb) (.leaf 0x1583))) (.fork (.fork (.leaf 0x1f13) (.leaf 0x94724f4933)) (.fork
      (.leaf 0x7c3d599) (.leaf 0x179b)))) (.fork (.fork (.fork (.leaf 0x1a3468c9a3068b9a2c)
      (.leaf 0xbc02ef8af3)) (.fork (.leaf 0x68b4e0f) (.leaf 0xfa7))) (.fork (.fork
      (.leaf 0x6a6ca4f) (.leaf 0x9a324f4931)) (.leaf 0x566158e5610af3))))))

/-- A part of `db10_906`. -/
def db10_906_7 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x24f493b) (.leaf 0xe4038d8c3f)) (.fork
      (.leaf 0x1d8928fc9ad) (.leaf 0x15973e74931))) (.fork (.fork (.leaf 0x201a80620168052012)
      (.leaf 0x8df14a94ca1326)) (.fork (.leaf 0x5614f93) (.leaf 0x19fa)))) (.fork (.fork (.fork
      (.leaf 0x498125e) (.leaf 0xbca2f00af5)) (.fork (.leaf 0x764cbc5) (.leaf 0x3e9c933))) (.fork
      (.fork (.leaf 0x2503) (.leaf 0x158c3e48acd2688933)) (.fork (.leaf 0x1f116a75a07)
      (.leaf 0x219b))))) (.fork (.fork (.fork (.fork (.leaf 0x2f28bc82f18bc4)
      (.leaf 0x24f88df14a44ca0eb5)) (.fork (.leaf 0x61d4b0d) (.leaf 0x56089a3))) (.fork (.fork
      (.leaf 0x1a1d) (.leaf 0x6a89aa06a71a9a)) (.fork (.leaf 0x19fb5635577) (.leaf 0x14b3))))
      (.fork (.fork (.fork (.leaf 0x5e8579d) (.leaf 0x82397a646d8d41)) (.fork (.leaf 0x1a353364c93)
      (.leaf 0x1c0d))) (.fork (.fork (.leaf 0x5e84a43) (.leaf 0x2928a40251893c)) (.fork
      (.leaf 0x1a0462209b7) (.leaf 0xe40)))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x2938a4c2928a48) (.leaf 0x220a82397a646d8d43)) (.fork (.leaf 0x1f0f292c9b7)
      (.leaf 0x93d24c40c1))) (.fork (.fork (.leaf 0x62040c1) (.leaf 0x238652b9332)) (.fork
      (.leaf 0x1875560d56d) (.leaf 0xa44)))) (.fork (.fork (.fork (.leaf 0x52cd4ad)
      (.leaf 0x17aa5e81563)) (.fork (.leaf 0x21a12d74b49) (.leaf 0xf9d))) (.fork (.fork
      (.leaf 0x3e749ad) (.leaf 0x560d5702adc9a3251493d)) (.fork (.leaf 0xc92322093b)
      (.leaf 0x1899))))) (.fork (.fork (.fork (.fork (.leaf 0x3e54f93) (.leaf 0xa4828f8979251093a))
      (.fork (.leaf 0x1a352d74b17) (.leaf 0x1d89))) (.fork (.fork (.leaf 0x764c0c1)
      (.leaf 0x88020845e711ac)) (.fork (.leaf 0x762558f) (.leaf 0x14a3)))) (.fork (.fork (.fork
      (.leaf 0x1a0c6829a086819a04) (.leaf 0x52c94a8)) (.fork (.leaf 0x629ce05) (.leaf 0x1327)))
      (.fork (.fork (.leaf 0x68149b9) (.leaf 0x2b349a324f4931)) (.leaf 0x3ea0f9e3e50acd))))))
      (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x26e49b7) (.leaf 0x2200821179c46b0d39))
      (.fork (.leaf 0x1d9329249ad) (.leaf 0x15832b2c931))) (.fork (.fork (.leaf 0x8e1e385)
      (.leaf 0x2c58b0c)) (.fork (.leaf 0x565cfa7) (.leaf 0xb17)))) (.fork (.fork (.fork
      (.leaf 0x4cdd333) (.leaf 0x13364cb1261)) (.fork (.leaf 0x7c3cbc7) (.leaf 0x565c93c))) (.fork
      (.fork (.leaf 0xc3f251c93d) (.leaf 0x15965631582)) (.fork (.leaf 0x2387823e017)
      (.leaf 0x93b))))) (.fork (.fork (.fork (.fork (.leaf 0x34e0d36) (.leaf 0x25028e194ae4cc8ebf))
      (.fork (.leaf 0x191d2f04b0d) (.leaf 0x3e480c1))) (.fork (.fork (.leaf 0x1c0f)
      (.leaf 0x868219e866a198)) (.fork (.leaf 0x1a05565d57b) (.leaf 0xe0f)))) (.fork (.fork (.fork
      (.leaf 0x18866211882620187e) (.leaf 0x8e194ae4cc8ebd)) (.fork (.leaf 0x867ccd9)
      (.leaf 0x11b0))) (.fork (.fork (.leaf 0x61fc9af) (.leaf 0x1d8967e958d26b493c)) (.fork
      (.leaf 0x26e09ae2690933) (.leaf 0x219f)))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x2b08ac0) (.leaf 0xcd83338c3f)) (.fork (.leaf 0x46c4bbf) (.leaf 0x24c40c1))) (.fork
      (.fork (.leaf 0x1917) (.leaf 0x647191a6461914)) (.fork (.leaf 0x187f563556d) (.leaf 0xa3f))))
      (.fork (.fork (.fork (.leaf 0x55e957855d9574) (.leaf 0x61d09a3)) (.fork (.leaf 0x6264c89)
      (.leaf 0xbc7))) (.fork (.fork (.leaf 0x3e9c9b9) (.leaf 0xf943e48acb2688933)) (.fork
      (.leaf 0x157a55c0977) (.leaf 0x18ad))))) (.fork (.fork (.fork (.fork (.leaf 0x46c51ab)
      (.leaf 0xbc82ef8af3)) (.fork (.leaf 0x704cbc1) (.leaf 0x2d20b3e))) (.fork (.fork
      (.leaf 0x2083) (.leaf 0x565cf943e48acd)) (.fork (.leaf 0x1c116465879) (.leaf 0x24f6))))
      (.fork (.fork (.fork (.leaf 0x6de9b78) (.leaf 0x2f28bc0)) (.fork (.leaf 0x8664e41)
      (.leaf 0xf95))) (.fork (.fork (.leaf 0x1c0d28fc9a3) (.leaf 0x5608f943e48acd))
      (.leaf 0x566158e5610af5))))))

/-- A part of `db10_906`. -/
def db10_906_8 : Bank ℕ :=
  .fork db10_906_6 db10_906_7

/-- A part of `db10_906`. -/
def db10_906_9 : Bank ℕ :=
  .fork db10_906_4 db10_906_8

/-- The clauses of the refutation of the board 10_906. -/
def db10_906 : Bank ℕ :=
  db10_906_9

end RACatalog.S4N0.RA2997
