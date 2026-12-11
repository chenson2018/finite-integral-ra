/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Theory.Bounded2997

/-!
# The board 8_16 of $2997_{3013}$

The board of the chart 16 of the far graphs on 8 vertices, and the clauses of its refutation
(`Solution.Theory.Bounded`): clause `i` is `clauseOf 14 (db8_16.read i)`.
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S4N0.RA2997

open Cslib.RelationAlgebra Bounded

/-- The board 8_16. -/
def board8_16 : Board :=
  ⟨40,
    (words [0x842108410842101, 0x86308863088630a1, 0x8822088630886308, 0x5ad6b58442082820,
        0xf7bdef7bdef7ad6b, 0xef7bdef7bdef7bde, 0xd6b588410448f7bd, 0xbdef7bdef7ad6b5a,
        0x7bdef7bdef7bdef7, 0xb588208888f7bdef, 0xef7bdef7ad6b5ad6, 0xdef7bdef7bdef7bd,
        0x84111088f7bdef7b, 0x7bdef7ad6b5ad6b5, 0xf7bdef7bdef7bdef, 0x221048f7bdef7bde,
        0xdef7ad6b5ad6b582, 0xbdef7bdef7bdef7b, 0x5ad0f7bdef7bdef7, 0x420c6418c6306d6b,
        0xef7bdef7bdef7908, 0xd0f7bde31bdef7bd, 0x8c6418c609ad6b5a, 0x7bdef7908423def7,
        0xf7bde31bdef7bdef, 0x8318c131ad6b5ad0, 0x8423def7bdef78c, 0x8c6f7bdef7bdef79,
        0x182631ad6b5ad0f7, 0xf7bdef7bdef78c83, 0x6f7bdef7908423de, 0xc631ad6b5ad0f78c,
        0xbdef7bdef7906304, 0x7908423def7bdef7, 0x422d6b5ad031bdef, 0x6318c631906098c6,
        0xdef7bdef7bdef78c, 0xad6b5ad031bde423, 0x7bdef79013190831, 0xf78c6318c631bdef,
        0x6b5ad031908f7bde, 0xdef7828420c631ad, 0xbdef7bdef7bdef7b, 0x7bc2420c6318c631,
        0x307de37bdef23def, 0xfffffffffffffcc6, 0xc6ffffffffffffff, 0xbde37bdef23def7b,
        0xfffffffffffcc609, 0xffffffffffffffff, 0xe37bdef23def7bc6, 0xfffffffffcc131bd,
        0xffffffffffffffff, 0x7bdef23def7bc4ff, 0xfffffffc2631bde3, 0xffffffffffffffff,
        0xde47bdef7bc2ffff, 0xcc6307fffffde37b, 0xffffffffffffffff, 0x47bdef7bc6ffffff,
        0x609bfffffde37bde, 0xffffffffffffffcc, 0xbdef7bc6ffffffff, 0x1bfffffde37bde47,
        0xffffffffffffcc13, 0xef7bc4ffffffffff, 0xfffffde37bde47bd, 0xffffffffffc2631b,
        0x7bc2ffffffffffff, 0xfffc6f7bc8f7bdef, 0xfffcc6307fffffff, 0xc6ffffffffffffff,
        0xfc6f7bc8f7bdef7b, 0xfcc609bfffffffff, 0xffffffffffffffff, 0x6f7bc8f7bdef7bc6,
        0xc131bffffffffffc, 0xfffffffffffffffc, 0x7bc8f7bdef7bc4ff, 0x31bffffffffffc6f,
        0xfffffffffffffc26, 0x1ef7bdef7bc2ffff, 0xfffffffffffc6f79, 0xffffffcc6307ffff,
        0xf7bdef7bc6ffffff, 0xfffffffffc6f791e, 0xffffcc609bffffff, 0xbdef7bc6ffffffff,
        0xfffffffc6f791ef7, 0xffcc131bffffffff, 0xef7bc4ffffffffff, 0xfffffc6f791ef7bd,
        0xc2631bffffffffff, 0x7bc2ffffffffffff, 0xffcdef23def7bdef, 0xffffffffffffffff,
        0xc6fffffffcc6307f, 0xcdef23def7bdef7b, 0xffffffffffffffff, 0xfffffffcc609bfff,
        0xef23def7bdef7bc6, 0xffffffffffffffcd, 0xfffffcc131bfffff, 0x23def7bdef7bc4ff,
        0xffffffffffffcdef, 0xfffc2631bfffffff, 0xde31bdef7bc2ffff, 0xffffffffffcde47b,
        0x7ffffffffffffff, 0x31bdef7bc4fffff3, 0xffffffffcde47bde, 0xffffffffffffffff,
        0xbdef7bc2fffff09b, 0xffffffcc8f78c6f7, 0xffffffffffffffff, 0xef7bc4ffcc1fffff,
        0xffffcc8f78c6f7bd, 0xffffffffffffffff, 0x7bc2ffc26fffffff, 0xffd0631bdef7bdef,
        0xffffffffffffffff, 0xc4307fffffffffff, 0xd0631bdef7bdef7b, 0xffffffffffffffff,
        0x9bfffffffffffff]),
    (words [0x0, 0x3e00000000000000, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
        0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x3c8000000000000, 0x0, 0x0, 0x800000000000000, 0x3c, 0x0,
        0x0, 0x3c010, 0x0, 0x0, 0x3c001000, 0x0, 0x0, 0x3c000200000, 0x0, 0x0, 0xc000020c00000,
        0x0, 0x0, 0x3000002300000000, 0x0, 0x0, 0x1c0000000000, 0xc0])⟩

/-- A part of `db8_16`. -/
def db8_16_0 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x448110) (.leaf 0xa844a6d))
      (.leaf 0x369ba86e9fd)) (.fork (.leaf 0x13e7305cb6d) (.leaf 0xda06b84a7d4c5f2ddcb6d))) (.fork
      (.fork (.leaf 0xb4c6d2f) (.leaf 0xad82b389db)) (.fork (.leaf 0x2d1f441d0bd)
      (.leaf 0xda46ea7b4daa00569cc5f)))) (.fork (.fork (.fork (.fork (.leaf 0x4049010)
      (.leaf 0x12582a20111)) (.leaf 0x381bbafeeaf)) (.fork (.leaf 0x2b8d3774d97)
      (.leaf 0xb48ed14a715417317cb6d))) (.fork (.fork (.leaf 0x14192ae49dd) (.leaf 0x509941c))
      (.fork (.leaf 0xb4cd3dd) (.leaf 0xe072ec5baeed22b456ce555d93db4a9ca74))))) (.fork (.fork
      (.fork (.fork (.fork (.leaf 0x303cc0d) (.leaf 0xbb2aeaeb49ad1eb471562556125b379cc1029fc11d))
      (.leaf 0x39b5ae96b9b)) (.fork (.leaf 0x2d2f317cc0f) (.leaf 0xe6deba0ae7ab98a85811d))) (.fork
      (.fork (.leaf 0xb4326cc9a9) (.leaf 0x55a93da49290ba3668c0a29e811d)) (.fork (.leaf 0xb47d24b)
      (.leaf 0x2ec0b4d2d32b4b2ba04f74da1317cc18301011d)))) (.fork (.fork (.fork (.leaf 0x55e5577)
      (.leaf 0xf743da8e83)) (.fork (.leaf 0xae8cf87) (.leaf 0x3691b47ea0c4910c5f3014b5929f89c7)))
      (.fork (.fork (.leaf 0x2d332b6ca7f) (.leaf 0x14265091422)) (.fork (.leaf 0x2b8ba7d69b1)
      (.leaf 0xa6ed3c9)))))) (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x2b08ac0)
      (.leaf 0xa84523d)) (.leaf 0x3683ae3eb8d)) (.fork (.leaf 0x2a1b31acbfd)
      (.leaf 0x3697da0eba7569cf75317cac3))) (.fork (.fork (.leaf 0x2a0b)
      (.leaf 0x2ec4bae95744f9cda4)) (.fork (.leaf 0x29bd4935239) (.leaf 0x3698d9c3648d88)))) (.fork
      (.fork (.fork (.fork (.leaf 0x4a8129e4a7129a) (.leaf 0x3694bad8111))
      (.leaf 0x1258493924448e8e81)) (.fork (.leaf 0x5074f6b)
      (.leaf 0xe06ed30b4bab8ea836a013dd4113))) (.fork (.fork (.leaf 0x2b852ae4a77)
      (.leaf 0xb4f2d149ab)) (.fork (.leaf 0x2b9956ed567) (.leaf 0x3695b456baaae8ab87a81aa00)))))
      (.fork (.fork (.fork (.fork (.fork (.leaf 0x36acda5)
      (.leaf 0xbaf2d2cae7ab9ca86957455a924643210be3658d8c29d8111)) (.leaf 0x3695b4ded15)) (.fork
      (.leaf 0xe97341ccdf) (.leaf 0xaeaeb96ae315664910c5f))) (.fork (.fork (.leaf 0xd9d29f49b5)
      (.leaf 0xa8515564f1cd86)) (.fork (.leaf 0x29f5505d3c9) (.leaf 0x12a9)))) (.fork (.fork (.fork
      (.leaf 0xae2eb89) (.leaf 0xb48ad1855b124d3030a7c)) (.fork (.leaf 0x55e50c9)
      (.leaf 0xda452584910c5f))) (.fork (.fork (.leaf 0xde13144b43)
      (.leaf 0xda369b356cd5a74070e9539dcde73374c5f2db4ac327749a9)) (.fork (.leaf 0x2d2da8369bd)
      (.leaf 0x13dc48ecc03))))))

/-- A part of `db8_16`. -/
def db8_16_1 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x29d4a71) (.leaf 0xa864bfd))
      (.leaf 0x2ea9ae26b57)) (.fork (.leaf 0x29c53054bf7) (.leaf 0xc492ddc9ab))) (.fork (.fork
      (.leaf 0xda0b680) (.leaf 0x2a14a8295564f1cd86)) (.fork (.leaf 0x38214445107)
      (.leaf 0xda06ba23680d8c317cc192a00a7529b0113)))) (.fork (.fork (.fork (.fork
      (.leaf 0x432d0c7) (.leaf 0x3681b472d1aae115a755ad5625561417379cd963630111))
      (.leaf 0xa8a2a00a7629b09bd)) (.fork (.leaf 0x2d3737dcd9d) (.leaf
      (words [0x7a29d0a6a279c9ab, 0x10aa3680c5f2dd4a, 0x6f55744f6d24e42d, 0xab4ded30b48d5c55,
      0x2eb])))) (.fork (.fork (.leaf 0x2a032b0ca69) (.leaf 0x3a5cd05337c9bf)) (.fork
      (.leaf 0x2a0356cd559) (.leaf 0x2d23493cb7727949a9))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x31acc67) (.leaf 0xda06d2bb4615c556f55b355b14174938a7f26a411d))
      (.leaf 0x2ec1b4a6ce7)) (.fork (.leaf 0x2ec13184c1b) (.leaf 0x505cc492db49ab))) (.fork (.fork
      (.leaf 0xc152a149a9) (.leaf 0xb4daba6a858f85)) (.fork (.leaf 0xbad525b)
      (.leaf 0xb45ed14a7d4c5f)))) (.fork (.fork (.fork (.leaf 0x2a06a812a02a8029fe)
      (.leaf 0xae42b8655812413000a70)) (.fork (.leaf 0xbaacf6d)
      (.leaf 0xda46a0c56c52584910c5f2b0ca66))) (.fork (.fork (.leaf 0x2ec92b64a8b)
      (.leaf 0xbadaeb4bac2eae)) (.fork (.leaf 0x2ba1a8269b3)
      (.leaf 0x2d23b472baaa86924e303ca7a29d0a6a)))))) (.fork (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x2dd8b74) (.leaf 0xb4dad2c55b0d9c)) (.leaf 0x3697ae9eb89)) (.fork
      (.leaf 0x2ba331a4c03) (.leaf
      (words [0x7429989bd26cc9ab, 0xc5f3058c042dd4a, 0xf1d258493923a363, 0xd57155bd55d15604,
      0xba6ae82a10a8029b, 0x9ad22b46ad16b452, 0xbaa2d2eb4aad28b4, 0x3697da46eba])))) (.fork (.fork
      (.leaf 0xb45411d) (.leaf 0xe09381a56c14273dc0de0)) (.fork (.leaf 0xae15241)
      (.leaf 0xd9c3668d973620d86)))) (.fork (.fork (.fork (.fork (.leaf 0x5575559) (.leaf 0x2ce5))
      (.leaf 0x2ec0b4c2ba0a840f7b)) (.fork (.leaf 0xa824f7b) (.leaf 0x381ada46d1f317cc05))) (.fork
      (.fork (.leaf 0x2ba92b64a77) (.leaf 0xc5f311cb752db4b4d)) (.fork (.leaf 0x2d37571d56d)
      (.leaf 0xbaf2d3aaeaa9fd55d156655813e44f6d3c742d0f753680d963050a84))))) (.fork (.fork (.fork
      (.fork (.fork (.leaf 0x3a08e80) (.leaf 0xa7f15a7496123d2a20111)) (.leaf 0x382bb4d6d1f))
      (.fork (.leaf 0x15c537d4d05) (.leaf 0x2d27b48ab84317cb6d))) (.fork (.fork (.leaf 0x491ca75)
      (.leaf 0x55c12504300da03040a80)) (.fork (.leaf 0xae8d3d3) (.leaf 0xacb)))) (.fork (.fork
      (.fork (.leaf 0xaeaeba5) (.leaf 0x3820da4129b3180ad0)) (.fork (.leaf 0x2b8543f50b1)
      (.leaf 0xe076eafb4aad21a834f75))) (.fork (.fork (.leaf 0x493cc0f)
      (.leaf 0xbb16d19a7d69bd3374c5f2ddcb6d)) (.fork (.leaf 0x3681a81e9f5)
      (.leaf 0x2d36b4d0a7f))))))

/-- A part of `db8_16`. -/
def db8_16_2 : Bank ℕ :=
  .fork db8_16_0 db8_16_1

/-- A part of `db8_16`. -/
def db8_16_3 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x27709da) (.leaf 0xbb24a89))
      (.leaf 0x2d19ae16b4b)) (.fork (.leaf 0x156d3034b77) (.leaf 0xbb12d36b4d2ba6ae92a14))) (.fork
      (.fork (.leaf 0x2eb6bad2eb2bac2eae) (.leaf 0x3190c5a2dd0b6d2d30b42)) (.fork
      (.leaf 0x2eaf441d0c7) (.leaf 0x3691317cac3)))) (.fork (.fork (.fork (.fork (.leaf 0x42d50b3)
      (.leaf 0x125929d4111)) (.leaf 0x3821bb06eb7)) (.fork (.leaf 0x2ce53694d9b)
      (.leaf 0xda5ea17a8429faa7d155c4f1cddd))) (.fork (.fork (.leaf 0x15b12b049e5)
      (.leaf 0x9e526f49a9)) (.fork (.leaf 0xda4541b) (.leaf 0xb48ad15b3953db))))) (.fork (.fork
      (.fork (.fork (.fork (.leaf 0x317cc5b) (.leaf
      (words [0x42b04a8829d011d, 0xd258493923a3dacc, 0x6cd5a75589558496, 0x9aeaaa16a8029f95,
      0xbb2aec]))) (.leaf 0x2eb1b486ce5)) (.fork (.leaf 0x2d3931a4c11) (.leaf
      (words [0x183010b4d2a209bd, 0x2a0856f524e317cc, 0x486ba0ae62b8ea83, 0xba9ad2eb4a2d22b,
      0x39b7da0eec])))) (.fork (.fork (.leaf 0xb7527949a9) (.leaf 0x4aa911a31a8ada)) (.fork
      (.leaf 0x2d3b4aad251) (.leaf 0xb4669f950653db)))) (.fork (.fork (.fork (.leaf 0x56f55bb)
      (.leaf 0xa8129fa55692372fe8a6a)) (.fork (.leaf 0xb47cf73)
      (.leaf 0xda5f691ae82a0c4961244317cc022b04a66))) (.fork (.fork (.leaf 0x2eaf2b04a89)
      (.leaf 0x29b34f94113)) (.fork (.leaf 0x2b8da7d69b3) (.leaf 0x2ba4a6c53c72a20a7e29c0a67))))))
      (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x2b64ad7) (.leaf 0x2d1a55b924b3038a7e))
      (.leaf 0x3695ae9eb85)) (.fork (.leaf 0x2b8f3144c03) (.leaf 0xe07368c56f0c5f))) (.fork (.fork
      (.leaf 0xae4c113) (.leaf 0x3692da2141b)) (.fork (.leaf 0xa81523b)
      (.leaf 0xb752dac9e727749ab)))) (.fork (.fork (.fork (.fork (.leaf 0x5075417) (.leaf 0x2b54))
      (.leaf 0x157655b15625560e97)) (.fork (.leaf 0xa7d4f69)
      (.leaf 0x381bbabaa10a8369c743f0c5f3058c0f))) (.fork (.fork (.leaf 0x2b9f2b3ca75)
      (.leaf 0xadb27989db27249ab)) (.fork (.leaf 0x2d15569d571) (.leaf 0x2d18b452baaae9ab87)))))
      (.fork (.fork (.fork (.fork (.fork (.leaf 0x3794de1)
      (.leaf 0xe0af81bbad2eaeb47957955c0de7303c111)) (.leaf 0x381db4c6d1f)) (.fork
      (.leaf 0x129b37accf1) (.leaf 0x3681b48ad143dac113))) (.fork (.fork (.leaf 0xf692ae49bf)
      (.leaf 0x381c56c94273dc8de2)) (.fork (.leaf 0x2b554f953d1) (.leaf 0x3689)))) (.fork (.fork
      (.fork (.leaf 0xae76b9b) (.leaf 0xbadaeac55e92553068a8a)) (.fork (.leaf 0x29f543f50a9)
      (.leaf 0x2a28a8029d8a6c))) (.fork (.fork (.leaf 0x101b2dacb57)
      (.leaf 0x56a0e96317cc512db4b4f2d0c9a9)) (.fork (.leaf 0x2eafa80e9c5)
      (.leaf 0x36834f70113))))))

/-- A part of `db8_16`. -/
def db8_16_4 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x29fca7d) (.leaf 0xbb2cc19))
      (.leaf 0x2ebbae6eb55)) (.fork (.leaf 0x2a0f317cbfb) (.leaf 0xe076ec1b478f75))) (.fork (.fork
      (.leaf 0xe08781b) (.leaf 0x2ba6ae715624f4cd92)) (.fork (.leaf 0x556d23b)
      (.leaf 0x2d2355a924e317ca7e)))) (.fork (.fork (.fork (.fork (.leaf 0x48f523b)
      (.leaf 0xe092d21509d41748ec111)) (.leaf 0xda63670d923620cdd)) (.fork (.leaf 0x2ed7383cda7)
      (.leaf
      (words [0x7529c09e726ac11d, 0x524644450ab3774b, 0x7ea9f457155bd4f7, 0xae7ab84a81aa04a,
      0x697da47683bac6ba, 0x3])))) (.fork (.fork (.leaf 0x2a1b2b64a6b)
      (.leaf 0xbb12ec2bad957a3ddcc6b2b6ca8a2a18a84)) (.fork (.leaf 0x2b85569d563)
      (.leaf 0x2dacb4f2d149e427749a9))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x3634d89)
      (.leaf
      (words [0x142feca8429d4111, 0x10be3774da03630c, 0x5d157055a9254491, 0xcae4ab8dad5ea1a5,
      0x2eb]))) (.leaf 0x3683b486d15)) (.fork (.leaf 0x3683314cc49)
      (.leaf 0xe08768dbb02d34b492d22b47ad14ae395bb36a8c5f2db49dd26f411d))) (.fork (.fork
      (.leaf 0xce7271c9b3) (.leaf 0xbab9259)) (.fork (.leaf 0x29b14f453c7)
      (.leaf 0xb4513dd3680c5f)))) (.fork (.fork (.fork (.leaf 0xa86ea15) (.leaf 0x2b8eae11245))
      (.fork (.leaf 0x39b53e14f7b) (.leaf 0xda46a17a8353c7317ca67))) (.fork (.fork
      (.leaf 0xd052dd4b43) (.leaf 0xda6eec4baa6d36b4c2d22b452ce5a7d29b3505cf873dacda02db49dd))
      (.fork (.leaf 0x2d15a7e69bb) (.leaf 0x29b14f71258)))))) (.fork (.fork (.fork (.fork (.fork
      (.fork (.leaf 0x300cc01) (.leaf 0xbb16eb4bab956a493c11d)) (.leaf 0x381dae76b93)) (.fork
      (.leaf 0x2d153124c0b) (.leaf
      (words [0x42dd4b4f29989ab, 0x53c73decc5f3060c, 0x486d14ae3aa03a6f, 0xbaf2ea6b4bad2ab,
      0x9b7da5f691da0eec, 0x3])))) (.fork (.fork (.leaf 0x2eb3)
      (.leaf 0x15584f2123842a0d882fe0a68)) (.fork (.leaf 0x2ba14a85247)
      (.leaf 0x2d19ae12b555064f6b)))) (.fork (.fork (.fork (.leaf 0x55bd56b)
      (.leaf 0x2ec6b4daba6a858f87)) (.fork (.leaf 0xae3cf71) (.leaf 0xcdd2dacb4f26f49a9))) (.fork
      (.fork (.leaf 0x2d232b0ca7d) (.leaf 0x2ce5ad5e9b35084f75)) (.fork (.leaf 0x368356cd5a9)
      (.leaf 0xb462baaae993db3dd4c04))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x3dd8f743dc8f70) (.leaf 0x29fca7d52582a20111)) (.leaf 0x3683babeea7)) (.fork
      (.leaf 0x29f5376cd89) (.leaf 0x2ce54f753c9))) (.fork (.fork (.leaf 0x4aacad9)
      (.leaf 0x43210be42d10aa)) (.fork (.leaf 0x2d1f508d3db) (.leaf 0xbb2ad15b396baa55d8c04))))
      (.fork (.fork (.fork (.leaf 0x2d26b492d22b482d1e) (.leaf 0x382ada692a531a8ada)) (.fork
      (.leaf 0x2ba144450b7) (.leaf 0xe06b697da469f9317c11d))) (.fork (.fork (.leaf 0x4aa4c69)
      (.leaf
      (words [0x85379cd96363011d, 0xab84a85aa14a6f4f, 0xaaad24b47ab8cae2, 0x1bb12eb4babaeacb,
      0xe09768]))) (.fork (.leaf 0x368da8369f9) (.leaf 0x141c5061416))))))

/-- A part of `db8_16`. -/
def db8_16_5 : Bank ℕ :=
  .fork db8_16_3 db8_16_4

/-- A part of `db8_16`. -/
def db8_16_6 : Bank ℕ :=
  .fork db8_16_2 db8_16_5

/-- A part of `db8_16`. -/
def db8_16_7 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x26d49b3) (.leaf 0xae7ca75))
      (.leaf 0x39b7a85ea0d)) (.fork (.leaf 0x15572fdcb75) (.leaf 0xbb12d36b4d2ba6ae90f85))) (.fork
      (.fork (.leaf 0xb4eed37) (.leaf 0xada2b409dd)) (.fork (.leaf 0x2d3544550bb)
      (.leaf 0x3691ba9cc5f303cac1)))) (.fork (.fork (.fork (.fork (.leaf 0x42b50a9)
      (.leaf 0xa8692593038c0529d4111)) (.leaf 0x381fbaeeeaf)) (.fork (.leaf 0x2b9d37b4d93)
      (.leaf 0xb48d56a494124e3028a7a))) (.fork (.fork (.leaf 0x156b29ec9e5) (.leaf 0xce92d649c9))
      (.fork (.leaf 0x2eaf50853e7) (.leaf 0xb48ad15b396baa55ed3db))))) (.fork (.fork (.fork (.fork
      (.fork (.leaf 0x3064c17) (.leaf 0x2ecababad1f496c111)) (.leaf 0x2ea9b466ce7)) (.fork
      (.leaf 0x2d313184c11) (.leaf
      (words [0x22b3ca8826f411b, 0x15bd49192443db4c, 0xe7ab98ae3aa0ca82, 0xab4a2d21b396ba0a,
      0x683baeeea6b4bad2, 0xda47])))) (.fork (.fork (.leaf 0xb57271c9a9) (.leaf 0x50710fc3db0ddc))
      (.fork (.leaf 0x2d2b4a6d24b) (.leaf 0x505cdaa317ca7e)))) (.fork (.fork (.fork
      (.leaf 0x56a55a7) (.leaf 0x142650711ab)) (.fork (.leaf 0xb46cf6b)
      (.leaf 0x3691b47ed1ca831244317cc052a00a7e))) (.fork (.fork (.leaf 0x2d3b2b6ca81)
      (.leaf 0xc5f311cb6d)) (.fork (.leaf 0x2b85a7f69b3) (.leaf 0x368356cd417)))))) (.fork (.fork
      (.fork (.fork (.fork (.fork (.leaf 0x2b44acd) (.leaf 0xad353d3)) (.leaf 0x368dae86b85))
      (.fork (.leaf 0x2b893124c03) (.leaf 0xc5f2ddcb6d))) (.fork (.fork (.leaf 0xad5c113)
      (.leaf 0xda5b68c56a14173da0dd8)) (.fork (.leaf 0xa7ed23b) (.leaf 0xda03668d933630d86))))
      (.fork (.fork (.fork (.fork (.leaf 0x4f713da) (.leaf 0x111)) (.leaf 0x157455a95605558e95))
      (.fork (.leaf 0x15bd3df4e97) (.leaf 0xe06eeafa842a0da804f75317cbfa))) (.fork (.fork
      (.leaf 0x2b932b0ca73) (.leaf 0x2b68ad0)) (.fork (.leaf 0x2ce555d556b)
      (.leaf 0xb462d16b450f6b))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x376cdd9)
      (.leaf 0x2ebb496d2582a20111)) (.leaf 0x3697b4ded19)) (.fork (.leaf 0xf8737dccdf)
      (.leaf 0x2d2dae82b9aae62b4d317cc0d29f49a9))) (.fork (.fork (.leaf 0xe77271c9bd)
      (.leaf 0xda2141b)) (.fork (.leaf 0xa8253c7) (.leaf 0x12a0)))) (.fork (.fork (.fork
      (.leaf 0xae4eb91) (.leaf 0xb482d1655a92513028a7a)) (.fork (.leaf 0xa7750ab)
      (.leaf 0x3691a835258317ca7e))) (.fork (.fork (.leaf 0xe972ddcb4f)
      (.leaf 0xda6ed35ae9ab843e1cf6b)) (.fork (.leaf 0x2ea7a7d69c7) (.leaf 0xbadd3dc4954113))))))

/-- A part of `db8_16`. -/
def db8_16_8 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x29dca75) (.leaf 0xaeacc05))
      (.leaf 0x2eafae5eb55)) (.fork (.leaf 0x29f53124bfb) (.leaf 0xda0eebbb4c6b8d56c9424))) (.fork
      (.fork (.leaf 0xda6f695) (.leaf 0x2ba4ae695604f44d90)) (.fork (.leaf 0x13d149051ab)
      (.leaf 0xb48d3db48ecda0317cc0a29f8a7b)))) (.fork (.fork (.fork (.fork (.leaf 0x441d103)
      (.leaf 0xae76b85)) (.leaf 0xc1a3040c062ff0b4d)) (.fork (.leaf 0x2eaf3794dab)
      (.leaf 0x2ebabaa15bd4960c162b3ca89))) (.fork (.fork (.leaf 0x2a0f2b3ca6d)
      (.leaf 0x3a54b772d3cb45)) (.fork (.leaf 0x2b4b55ad561) (.leaf 0x3683505cb75))))) (.fork
      (.fork (.fork (.fork (.fork (.leaf 0x33c8cf0) (.leaf 0x3825a86aa16a804c512b04a6a))
      (.leaf 0x3681b47ed15)) (.fork (.leaf 0x2ecb31a4c19)
      (.leaf 0xda4368db49ad22b486d14ae115bb4938c5f2db49db))) (.fork (.fork (.leaf 0xc512b049a9)
      (.leaf 0xa7d123b)) (.fork (.leaf 0x2ecb4aad25b) (.leaf 0x2ec0b45157a36a8c5f)))) (.fork (.fork
      (.fork (.leaf 0xa83ea0d) (.leaf 0xae42b8655812433000a70)) (.fork (.leaf 0xbabcf77)
      (.leaf 0xda46a0c4961244317ca66))) (.fork (.fork (.leaf 0xcdd2d34b43)
      (.leaf 0xbb0157a55c155c4f9d0be42a8e9536a8c5f)) (.fork (.leaf 0x2bb7a8be9b3)
      (.leaf 0xae929b14f71258)))))) (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x2fecbf9)
      (.leaf 0xb4514194f9cf6b)) (.leaf 0x381dae86b8f)) (.fork (.leaf 0x2ba331a4c07)
      (.leaf 0x56ccc512dd49a9))) (.fork (.fork (.leaf 0xb4a411d) (.leaf 0x2a2ea89155748f10ac))
      (.fork (.leaf 0xae3d241) (.leaf
      (words [0x7d29a09b526a4113, 0x8c5f3034bf82d14a, 0x680d9c3668d88361, 0xda7e55584f6d0be3,
      0x9b5b4dad34b4c2d2, 0x3]))))) (.fork (.fork (.fork (.fork (.leaf 0x5595563) (.leaf 0x13e4))
      (.leaf 0x2ec4b4d2ba4a850f85)) (.fork (.leaf 0xae14f6d) (.leaf 0xda455ba317cb762ae49ab)))
      (.fork (.fork (.leaf 0x2d172adca7b) (.leaf 0xb4794214f9cf75)) (.fork (.leaf 0x2eaf56cd57b)
      (.leaf 0xbaf2d2cae72a0c))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x3db4f67)
      (.leaf 0x29fc569d2582a20111)) (.leaf 0x382bb4eed27)) (.fork (.leaf 0x9a2cd8d)
      (.leaf 0xe09557a4f9d0ca3ddcde7317ca89))) (.fork (.fork (.leaf 0x4964a89)
      (.leaf 0xae9ab9c5588d92)) (.fork (.leaf 0x2d1550753db) (.leaf 0xbb2ad3aaeaaa1a)))) (.fork
      (.fork (.fork (.leaf 0xb466d17) (.leaf 0xe06b68a56e92a13168aca)) (.fork (.leaf 0x2b8f441d0b3)
      (.leaf 0x3691b47cc5f))) (.fork (.fork (.leaf 0x4964c1b)
      (.leaf 0xe097821bb12b92a85aa14a8095665088f853ddcd96)) (.fork (.leaf 0x3683a80e9f9)
      (.leaf 0xb4eeba655ad25848e8c182998111))))))

/-- A part of `db8_16`. -/
def db8_16_9 : Bank ℕ :=
  .fork db8_16_7 db8_16_8

/-- A part of `db8_16`. -/
def db8_16_10 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x29aca67) (.leaf 0xa83cbfb))
      (.leaf 0x2d21ae3eb4d)) (.fork (.leaf 0x15b13144b75) (.leaf
      (words [0x5f2fe0b6d29a09dd, 0xd3d142d0de73658c, 0x7ea9f9a6cd558505, 0x4ae46a0ca822a04a,
      0xd1ab452ce5ae9aba, 0xdad24b48ad1eb472, 0xbad2eaebab2eaab4, 0xe097821da06ec0])))) (.fork
      (.fork (.leaf 0xbb06ebb) (.leaf 0x12aa4a811ab)) (.fork (.leaf 0x2ecb446d0cb)
      (.leaf 0xda46d1ca840c5f)))) (.fork (.fork (.fork (.fork (.leaf 0x42fd0bd) (.leaf 0x2a20111))
      (.leaf 0x39b5bb16ebb)) (.fork (.leaf 0x2d1d3774da1) (.leaf 0x2ba042d4d96317c113))) (.fork
      (.fork (.leaf 0x29bd29f4a69) (.leaf 0xb772d149ab)) (.fork (.leaf 0x29f956a5559)
      (.leaf 0x15bb3a54d05))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x3184c5f)
      (.leaf 0xbb2abaaae16a16a7e55b3569d25b496124e48e8f6b2a2011d)) (.leaf 0x2eb1b47ece7)) (.fork
      (.leaf 0x2eaf3144c19) (.leaf 0xe6df697da46d2eb4aad28b46ad14ae9aa0d))) (.fork (.fork
      (.leaf 0xc0129c49a9) (.leaf 0xbabad1eae38f75)) (.fork (.leaf 0xbabd255)
      (.leaf 0xbafaebcbaead22b462ba4a8513dd3680c5f3010bfa)))) (.fork (.fork (.fork
      (.leaf 0xa6f29ba) (.leaf 0xa8129fa55692392fe8a6a)) (.fork (.leaf 0xb49cf75)
      (.leaf 0xda47681569cc5f))) (.fork (.fork (.leaf 0x2ec12b44a8b) (.leaf 0xa81aa04a80aa00))
      (.fork (.leaf 0x2b91a8069b1) (.leaf 0x2b91a6c53db)))))) (.fork (.fork (.fork (.fork (.fork
      (.fork (.leaf 0x2d38b4c) (.leaf 0x369657192a5)) (.leaf 0x369bae96b85)) (.fork
      (.leaf 0x2b9f3184c05) (.leaf 0x2d2f317cc0a29e89ab))) (.fork (.fork (.leaf 0xae9c113)
      (.leaf 0xe09381a56c14233dc0de0)) (.fork (.leaf 0x2a1b4aad23d) (.leaf 0xc5f2dd49a9)))) (.fork
      (.fork (.fork (.fork (.leaf 0x557155a5561556) (.leaf 0x13c9)) (.leaf 0x2eaeb47ab8ea7f8f75))
      (.fork (.leaf 0xa7f4f6b) (.leaf 0x368156c4c51))) (.fork (.fork (.leaf 0x2ba12b44a77)
      (.leaf 0x369a4444ddb)) (.fork (.leaf 0x2d2356cd56d) (.leaf 0xb45eb904f6cf75))))) (.fork
      (.fork (.fork (.fork (.fork (.leaf 0x379cde5) (.leaf 0x3681a7e55a7496123c2a20111))
      (.leaf 0x381bb4aed21)) (.fork (.leaf 0x156d3674d07) (.leaf
      (words [0x892a18a7429c8111, 0xd8c317cc043008a, 0x2f90aa3ddcde7368, 0xcae92b8a55893d24,
      0xe096eb])))) (.fork (.fork (.leaf 0x48eca6d) (.leaf 0x3790dda)) (.fork (.leaf 0x2b8950653d3)
      (.leaf 0xad5)))) (.fork (.fork (.fork (.leaf 0xae86b9f) (.leaf 0x2eaeba91259)) (.fork
      (.leaf 0x2a1144450ad) (.leaf 0xda46a0da6ecc5f))) (.fork (.fork (.leaf 0x48f4bfb)
      (.leaf 0x36a8da03658d8c)) (.fork (.leaf 0x2ebda8369c7) (.leaf 0x4f70113))))))

/-- A part of `db8_16`. -/
def db8_16_11 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x2a24a85) (.leaf 0xb4e50bf))
      (.leaf 0x3681ae5eb85)) (.fork (.leaf 0x2a113184bfd) (.leaf 0xda0ed31ae6ab8d56c9424))) (.fork
      (.fork (.leaf 0xa6c4111) (.leaf 0x2d3ab4c15704f6cda0)) (.fork (.leaf 0x55c524f)
      (.leaf 0x2d31b48d570505d23b42f8c5f)))) (.fork (.fork (.fork (.fork (.leaf 0x494524f)
      (.leaf 0x382bb498111)) (.leaf 0xdaa3680d963630cdf)) (.fork (.leaf 0x11173e1ce79)
      (.leaf 0x317cb6d))) (.fork (.fork (.leaf 0x2b852ae4a71) (.leaf 0xe0695ba4a78c5f)) (.fork
      (.leaf 0x2b9356cd563) (.leaf
      (words [0x963038bf829f8a68, 0x90b43dacde73680d, 0x5d15584f9d3c842f, 0x6ae8ab55a81157a5,
      0xeb4babad3aaeaaba, 0x381bbb2a])))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x3674d9b)
      (.leaf
      (words [0x143014a8429b0111, 0x10be3774da03630c, 0x5d156a495124448f, 0x2ae36b57a86aa0e5,
      0xbaf2d2caeaab9]))) (.leaf 0x368db4bed15)) (.fork (.leaf 0xe7933a4cdf) (.leaf
      (words [0xf82db4ab92774113, 0x8f773dacda0317cb, 0x6f55c755b13db42f, 0xb4aad21ae3a9f9a,
      0x821da06d36b4d2d3, 0xe097])))) (.fork (.fork (.leaf 0xd87299c9b3)
      (.leaf 0x381a56e92a13168aca)) (.fork (.leaf 0x29c54f953c7) (.leaf 0xc68)))) (.fork (.fork
      (.fork (.leaf 0xad5ab54) (.leaf 0xb48ad1855b124b3030a7c)) (.fork (.leaf 0x55950b5)
      (.leaf 0x3697da46ec1b47ea0d317cc0e2a10a7e))) (.fork (.fork (.leaf 0xd93300cb45)
      (.leaf 0xda37681a7d69b3569d29b3a54de73374c5f2db4ac32774111)) (.fork (.leaf 0x2d1fa80e9bb)
      (.leaf 0x4f712513dd4113)))))) (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x301cc05)
      (.leaf 0x368356a5417)) (.leaf 0x382bae96b8f)) (.fork (.leaf 0x2d213144c0b) (.leaf
      (words [0x42dd4b4f276c9ab, 0xe9bd3decc5f3060c, 0x4aad21b452b8ea80, 0x3bb02ebcba9ad2eb,
      0xe6df697da4768])))) (.fork (.fork (.leaf 0x368b) (.leaf 0x55813d049010b03640c0029c0113))
      (.fork (.leaf 0xb45524b) (.leaf
      (words [0x8629d0a7226a4111, 0x8c5f3010c022fe8a, 0xf490aa3630d88361, 0x7a85157655613dd4,
      0xec0bafaea8b4b2ba, 0x2]))))) (.fork (.fork (.fork (.leaf 0x55e957855d9574)
      (.leaf 0xde43768cf3)) (.fork (.leaf 0xae54f77) (.leaf 0xac127949a9))) (.fork (.fork
      (.leaf 0x2d2f2b44a7f) (.leaf 0x5084f75)) (.fork (.leaf 0x2b55a7169b1)
      (.leaf 0xb462a034f6d3c7))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x3ddcf73)
      (.leaf 0xaeaaa004960bfb2a20111)) (.leaf 0x3695bb16ea7)) (.fork (.leaf 0x2a253814d8d)
      (.leaf 0x2d25))) (.fork (.fork (.leaf 0x13db29ec9db) (.leaf 0x2b60ace)) (.fork
      (.leaf 0x2d1f509d3dd) (.leaf 0x368157155b3569d4174a9cb6d276c9b3)))) (.fork (.fork (.fork
      (.leaf 0x2d30b4bad2cb4aad28) (.leaf 0xe09369457112ab3190ad4)) (.fork (.leaf 0x2d1543f50bb)
      (.leaf 0xda5f683b4dad21ae82b96ae52b8eae1ab84a81aa04a7e69b3508cddd2daca75))) (.fork (.fork
      (.leaf 0x13d13004b6b) (.leaf 0xb452b96a7d4cdd317cb772db4113)) (.fork (.leaf 0x3697a86e9f5)
      (.leaf 0xb4ead38b4dad34))))))

/-- A part of `db8_16`. -/
def db8_16_12 : Bank ℕ :=
  .fork db8_16_10 db8_16_11

/-- A part of `db8_16`. -/
def db8_16_13 : Bank ℕ :=
  .fork db8_16_9 db8_16_12

/-- A part of `db8_16`. -/
def db8_16_14 : Bank ℕ :=
  .fork db8_16_6 db8_16_13

/-- A part of `db8_16`. -/
def db8_16_15 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x26a89a8) (.leaf 0xa86ca6b))
      (.leaf 0x3821a826a03)) (.fork (.leaf 0x14193124b6d)
      (.leaf 0xbb2aec0bab2eaabaa14174960daa2db49dd))) (.fork (.fork (.leaf 0xb4ded35)
      (.leaf 0x2b50aca27909dd26f09b2)) (.fork (.leaf 0x2d2f44450bf) (.leaf 0xda46ea7a800c5f))))
      (.fork (.fork (.fork (.fork (.leaf 0x42b10aa42a10a6) (.leaf 0xa8692593674c0529d4111))
      (.leaf 0x381dbaeeeaf)) (.fork (.leaf 0x2b8f3794d97)
      (.leaf 0x2ec0b4c2d2ab4a2a10a83aa08a6f4acf2a20a6a))) (.fork (.fork (.leaf 0x14232b0c9dd)
      (.leaf 0xe7933a49c9)) (.fork (.leaf 0x2ea950653e7) (.leaf 0x2d22b456ce555ed3db4a9cc04)))))
      (.fork (.fork (.fork (.fork (.fork (.leaf 0x3044c0f)
      (.leaf 0x3694bb2aec4bababa6507125b2a20111)) (.leaf 0x2ea7b45ece5)) (.fork
      (.leaf 0x2d31317cc0f) (.leaf
      (words [0x882a189dc26f49ab, 0xcc152dd4b432a28a, 0x8313e73e1cf7b317, 0xcb452ba0ae7aa10a,
      0x9b7da5f691bb02eb, 0x3])))) (.fork (.fork (.leaf 0xb4d26f49a9)
      (.leaf 0x15744f912544310da43050a84)) (.fork (.leaf 0xb49d24f)
      (.leaf 0xb4d141736a8d96317ca7e)))) (.fork (.fork (.fork (.leaf 0x55ed579)
      (.leaf 0x110243e10112d609c8)) (.fork (.leaf 0xb454f69) (.leaf 0xae42b8655812443014a70)))
      (.fork (.fork (.leaf 0x2d392b6ca7f) (.leaf 0x317cc53311cb6d)) (.fork (.leaf 0x2b85a7d69b3)
      (.leaf 0x4f6d3c9)))))) (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x2b44acb)
      (.leaf 0xbb0525b)) (.leaf 0x368dae6eb85)) (.fork (.leaf 0x2b553054c01)
      (.leaf 0x2d23508cac32a00a7e))) (.fork (.fork (.leaf 0x2b4b046c111)
      (.leaf 0x2ecabb0157a4f9cdaa)) (.fork (.leaf 0xa7d5237) (.leaf 0x3681317cc47)))) (.fork (.fork
      (.fork (.fork (.leaf 0x4f213c6) (.leaf 0xda50111)) (.leaf 0x1258493924448e8e83)) (.fork
      (.leaf 0x509cf75) (.leaf 0x2b99))) (.fork (.fork (.leaf 0x2b912b04a71)
      (.leaf 0xda0cac12adc9a9)) (.fork (.leaf 0x2ba55715561) (.leaf
      (words [0x772d64a8829f89a9, 0x123a364ccdd2fecb, 0x85aa00a6cd562491, 0xaae9aba2ae4ab88a,
      0x3824da52ba])))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x376cdd7)
      (.leaf 0x2eb4babad1fa7f0c182a20111)) (.leaf 0x369bb4ded15)) (.fork (.leaf 0xf7d37b4cdf)
      (.leaf 0xae82a14a8129fa55613d34f210c842f8daa3680d96317cbfa2fe0a6a29a0113))) (.fork (.fork
      (.leaf 0xdd92ae49b5) (.leaf 0x369456994173d98dd6)) (.fork (.leaf 0x2a0150853c7)
      (.leaf 0x111a)))) (.fork (.fork (.fork (.leaf 0x2b96ae52b92ae42b8e)
      (.leaf 0xb49ad1c55c124d3040a80)) (.fork (.leaf 0x55ed0c9) (.leaf 0xda46d31a835258317ca7e)))
      (.fork (.fork (.leaf 0xe792d64b4f) (.leaf 0x369bda36ec4bb02ebebaead2aae9ab84a71cf873df4f6b))
      (.fork (.leaf 0x2d37a85e9bd) (.leaf 0xda055c5569d4174f9d2a7369ca87))))))

/-- A part of `db8_16`. -/
def db8_16_16 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x29d4a73) (.leaf 0xae84c07))
      (.leaf 0x2eafae4eb55)) (.fork (.leaf 0x29f53124bf7) (.leaf 0x2ebab4aab9a))) (.fork (.fork
      (.leaf 0xda4768d) (.leaf 0x2a1aa84155c4f1cd8c)) (.fork (.leaf 0x382b446d107)
      (.leaf 0x2a01a7d54173680c5f3064a8029f8a6c29a811b)))) (.fork (.fork (.fork (.fork
      (.leaf 0x44191044409100) (.leaf 0x381bda32b84569d5623658111)) (.leaf 0xa8a2a00a7629b09bf))
      (.fork (.leaf 0x2eaf3794da5) (.leaf
      (words [0x8429e8a74279c9ab, 0x4da0317cc142dd4a, 0xf1d24e42d10aa377, 0x556f557455813db4,
      0xba0a83a9faa7d15c, 0xd2eaab4c2d23b396, 0x3697da46ebaba])))) (.fork (.fork
      (.leaf 0x2a0f2b44a6b) (.leaf 0x15a73a5cc472db49db)) (.fork (.leaf 0x2a155715557)
      (.leaf 0xda0d4172dd49ab))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x3378cdc)
      (.leaf 0xbb2eeb4bababa73dacc182a20111)) (.leaf 0x2ec3b4eece7)) (.fork (.leaf 0x2ec931a4c19)
      (.leaf 0xe6df69056ecc5f2dd49db27249a9))) (.fork (.fork (.leaf 0xc472adc9a9)
      (.leaf 0x2a0055592372fd8a66)) (.fork (.leaf 0x2ec14a8525b) (.leaf 0x2d14a7d4c5f)))) (.fork
      (.fork (.fork (.leaf 0xa81ea03) (.leaf 0xae52b8a55912413010a74)) (.fork (.leaf 0xbabcf71)
      (.leaf 0xda46a0c56c52584910c5f29989ab))) (.fork (.fork (.leaf 0x36812b04ab7)
      (.leaf 0xbb2aec8bb12ec2)) (.fork (.leaf 0x2ba5a8569b1) (.leaf 0x49690c93dacde73068a8a))))))
      (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x2ff0bfa2fe0bf6)
      (.leaf 0x156a49290ba3668c0a29e811d)) (.leaf 0x381bae86b8f)) (.fork (.leaf 0x2ba931acc05)
      (.leaf 0xae150fc))) (.fork (.fork (.leaf 0xb48c11d) (.leaf 0xe0e3810d05)) (.fork
      (.leaf 0xae35245) (.leaf 0x2ecabb02d2da6ccdaa3698113)))) (.fork (.fork (.fork (.fork
      (.leaf 0x5595561) (.leaf 0x13e7)) (.leaf 0x2ebcb4b2b9ca830f7d)) (.fork (.leaf 0xae14f67)
      (.leaf 0x36813144ac1))) (.fork (.fork (.leaf 0x2ce72a1ca7d) (.leaf 0xb4794213dd411d)) (.fork
      (.leaf 0x2ea956a5577) (.leaf 0x2ec4bb08c19))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x3db0f6a3da0f66) (.leaf 0xda0eb85569c11d)) (.leaf 0x382bb4e6d1f)) (.fork
      (.leaf 0x8dacd8d) (.leaf 0xa832a082b3ca6b))) (.fork (.fork (.leaf 0x493ca81)
      (.leaf 0xbb2ad3ab4dabaaae98f87)) (.fork (.leaf 0x2ce74f9d3dd) (.leaf 0xe0ab69a)))) (.fork
      (.fork (.fork (.leaf 0xb39ace4) (.leaf 0xe07368c56f129d3170acc)) (.fork (.leaf 0x2b8543f50b5)
      (.leaf 0x3683b48ed1cb46ad14))) (.fork (.fork (.leaf 0x4944c0f) (.leaf 0x3681569cab7)) (.fork
      (.leaf 0x3683a8169f5) (.leaf 0x2ecaa85d56b4960c1829d4111))))))

/-- A part of `db8_16`. -/
def db8_16_17 : Bank ℕ :=
  .fork db8_16_15 db8_16_16

/-- A part of `db8_16`. -/
def db8_16_18 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x279c9e5) (.leaf 0xbb24a8b))
      (.leaf 0x2d21ae46b4b)) (.fork (.leaf 0x15a7311cb75) (.leaf 0x2ec4b4dad34ae9aba4))) (.fork
      (.fork (.leaf 0x2ec0bafaebcbaeaeb8) (.leaf 0xc683178b6d)) (.fork (.leaf 0x2ebf44450c9)
      (.leaf 0x369156c8c5f)))) (.fork (.fork (.fork (.fork (.leaf 0x43010be42f10ba)
      (.leaf 0xae70d962a20111)) (.leaf 0x3825bb16eb1)) (.fork (.leaf 0x2d15376cd9d)
      (.leaf 0x2d1eb4529c5317cb6d))) (.fork (.fork (.leaf 0x29b329cca69)
      (.leaf 0x3a04b752b3c9e7276c9c926fc9a9)) (.fork (.leaf 0x29c555d5557)
      (.leaf 0x15a7505c9ab))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x317cc5d)
      (.leaf 0xa85aa00571523a2fd8a6b)) (.leaf 0x2eb7b47ece5)) (.fork (.leaf 0x2ea93124c17) (.leaf
      (words [0x882a189dc26f49ab, 0xc042dd4b4d2a28a, 0x6f55744938c5f306, 0x6b48ad21ae3aa0c5,
      0xec0baf2ea6b4bad2, 0x39b7da0e])))) (.fork (.fork (.leaf 0xbf7299c9a9)
      (.leaf 0xb452b84a7d0f6b)) (.fork (.leaf 0xbab5259) (.leaf 0xb466a164f6cc5f)))) (.fork (.fork
      (.fork (.leaf 0x571d5c5) (.leaf 0xa8029f655592392fd8a66)) (.fork (.leaf 0xb494f75)
      (.leaf 0xae42b8655812443000a75))) (.fork (.fork (.leaf 0x2ec12b3ca89) (.leaf
      (words [0x493058ac32a1811b, 0xcf7d379ccdd317cc, 0x893e74f4d29b3e1, 0x2ae12a06a8095b35,
      0x681badece7ae9ab9, 0x3]))) (.fork (.leaf 0x2b8fa8169b1)
      (.leaf 0xbb2abaaae9aba4ae8aa1a3060bfa)))))) (.fork (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x2b6cad9) (.leaf 0x381cda315bc)) (.leaf 0x3695aeaeb85)) (.fork (.leaf 0x2b8f3144c05)
      (.leaf 0xe6df697da46ebdbaa2d1ab45ad14ae9aba0a842a0856f52583058acf29d09bd))) (.fork (.fork
      (.leaf 0xae64113) (.leaf 0xda5b68c56a141d3da0dd8)) (.fork (.leaf 0x2a114a8523d)
      (.leaf 0xa7e54193dac113)))) (.fork (.fork (.fork (.fork (.leaf 0x50994245089420)
      (.leaf 0x29bb)) (.leaf 0x2ea4b452b84a7d0f6b)) (.fork (.leaf 0xa7ecf6b)
      (.leaf 0x381ba86aa10a7e10fc317ca6b))) (.fork (.fork (.leaf 0x2ba12b3ca75)
      (.leaf 0xda515a65068f66)) (.fork (.leaf 0x2d2156c556b) (.leaf 0xb45eb934f6cf75))))) (.fork
      (.fork (.fork (.fork (.fork (.leaf 0x3794de3)
      (.leaf 0xe06eb90558955c5561258491123c3dacc182fe8a8829a8111)) (.leaf 0x3821b4aed1f)) (.fork
      (.leaf 0x5094de5) (.leaf 0x3825baf13e73ddcde736acc5f2a24a86))) (.fork (.fork
      (.leaf 0x101d27749c9) (.leaf 0x4aa92a0)) (.fork (.leaf 0x2b87505d3d1) (.leaf 0xad8)))) (.fork
      (.fork (.fork (.leaf 0xae7eb9d) (.leaf 0xbad2eaa55e12573060a88)) (.fork (.leaf 0x2a03440d0a9)
      (.leaf 0x3691b4c2a0da6f4c5f))) (.fork (.fork (.leaf 0x48ecbfb) (.leaf 0xaeaaba05598d96))
      (.fork (.leaf 0x2eafa8069c7) (.leaf 0x2ec44f70113))))))

/-- A part of `db8_16`. -/
def db8_16_19 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x2a04a7f) (.leaf 0xa86d0ad))
      (.leaf 0x2ec5ae96b55)) (.fork (.leaf 0x2a11317cbfb) (.leaf 0x2d36ae9aa16))) (.fork (.fork
      (.leaf 0xe0af825) (.leaf 0x2d34b4a956a4f6cd9a)) (.fork (.leaf 0x559d245)
      (.leaf 0x2d31b48d41748ed0be317cc05)))) (.fork (.fork (.fork (.fork (.leaf 0x494124e493124a)
      (.leaf 0xda06eacbaaad21b472d1aa7e55b13d98111)) (.leaf 0xda43668d903618cdf)) (.fork
      (.leaf 0x39b737dcded) (.leaf 0xc5f2db4a75))) (.fork (.fork (.leaf 0x2b4b29eca71)
      (.leaf 0xba9ed17)) (.fork (.leaf 0x2b8f56cd561) (.leaf
      (words [0xa03658bf829a0113, 0xd3d34f210be379cd, 0x8129fa55995584f9, 0x4babad3ab4aabaaa,
      0x382be06eeb])))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x365cd91) (.leaf
      (words [0xfb2a10a6c2998111, 0x8ddd3680d8c3050b, 0x5d125448f123a42f, 0xcaeaab84a86aa005,
      0x368dbaf2d2]))) (.leaf 0x3683b47ed17)) (.fork (.leaf 0x3689317cc49) (.leaf
      (words [0xf82db4a682774113, 0x8f773dacda0317cb, 0x6f55584f6d24442f, 0x5bb02d30a8529f9a,
      0xe097821da06ec])))) (.fork (.fork (.leaf 0xd0527949b3) (.leaf 0x381a56e929b3168aca)) (.fork
      (.leaf 0x29bb4f6d3c7) (.leaf 0xb450c5f)))) (.fork (.fork (.fork (.leaf 0xa86ea17)
      (.leaf 0xae4ab8855892473008a72)) (.fork (.leaf 0x556d0ab)
      (.leaf 0xda5f691b4c2ba7a8355bd55d156a4f913c842f8da0317cc143038a8429f8111))) (.fork (.fork
      (.leaf 0xd872fdcb43) (.leaf 0xb48ad1855b124e3030a7c)) (.fork (.leaf 0x2d15a7d69bd)
      (.leaf 0xbaa1259)))))) (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x3014c03)
      (.leaf 0x2ecabb16ba6496124e4910c182a20111)) (.leaf 0x3821ae86b97)) (.fork
      (.leaf 0x2d153124c0f) (.leaf 0x2ec0ae82a10a832a08317cc183010b4f))) (.fork (.fork
      (.leaf 0x2ec7) (.leaf 0x55893d249090b23648c0229c8111)) (.fork (.leaf 0x2bab4aad247)
      (.leaf 0x1417317c9ab)))) (.fork (.fork (.fork (.leaf 0x55bd56d) (.leaf 0xde43768cf1)) (.fork
      (.leaf 0xae3cf77) (.leaf 0xe073691da04c5f))) (.fork (.fork (.leaf 0x2d1f2b0ca81)
      (.leaf 0x46c111)) (.fork (.leaf 0x39b7571d5bd) (.leaf 0x2d184f6cf6b))))) (.fork (.fork (.fork
      (.fork (.fork (.leaf 0x3ddcf71) (.leaf 0x29fc4960c182a20111)) (.leaf 0x3683babeead)) (.fork
      (.leaf 0x29fd3774d8d) (.leaf 0x2d1cb46ad14b3969f9505d3db))) (.fork (.fork
      (.leaf 0x13d129c49db) (.leaf 0xbb2aec455e53e7)) (.fork (.leaf 0x2d1f50853dd)
      (.leaf 0xe972db4b4f26cc9a9)))) (.fork (.fork (.fork (.leaf 0xb49ed21)
      (.leaf 0xe09b69657192a73198ad6)) (.fork (.leaf 0x2bab44650b5) (.leaf 0x3691b4c10be317c11d)))
      (.fork (.fork (.leaf 0x13c72fdcb6b) (.leaf 0xda06d14ae129f53658c5f2ddcb6d)) (.fork
      (.leaf 0x3695a85e9f5) (.leaf 0xae82b9eae72b9a))))))

/-- A part of `db8_16`. -/
def db8_16_20 : Bank ℕ :=
  .fork db8_16_18 db8_16_19

/-- A part of `db8_16`. -/
def db8_16_21 : Bank ℕ :=
  .fork db8_16_17 db8_16_20

/-- A part of `db8_16`. -/
def db8_16_22 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x26fc9bd) (.leaf 0xaeaca75))
      (.leaf 0x2ce7ad5eb4d)) (.fork (.leaf 0x15613004b75)
      (.leaf 0xae4ab8cae2ab88ae11562505d2442db49dd))) (.fork (.fork (.leaf 0xbaa6ea7)
      (.leaf 0xc683178b6b)) (.fork (.leaf 0x2d3b446d0c1) (.leaf 0x3691ba9cc5f)))) (.fork (.fork
      (.fork (.fork (.leaf 0x42d90b442c90b0) (.leaf 0x2d36b4d0c0f)) (.leaf 0x3821baf6eaf)) (.fork
      (.leaf 0x2ba737dcd93) (.leaf 0xae6ab8856f52443008acf29d4113))) (.fork (.fork
      (.leaf 0x15a72adc9e5) (.leaf 0x39e4c643168b6d2d5cad62b309e6276c9c9)) (.fork
      (.leaf 0x2eaf509d3e7) (.leaf 0x2d22b456ce555ed3db))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x3120c46) (.leaf
      (words [0x42a20a74276c9a9, 0x924e48e8c1a3060c, 0x85aa00571557055a, 0xcb472d16b396baaa,
      0x381bbb2ad2]))) (.leaf 0x2eafb48ece5)) (.fork (.leaf 0x2d3931acc0f)
      (.leaf 0x2ec0ae82a10a832a08317cc183010b4d))) (.fork (.fork (.leaf 0xb6b276c9a9)
      (.leaf 0x50991063dd8de6)) (.fork (.leaf 0x2d354a9524b) (.leaf 0xb482d1655a924e3028a7a))))
      (.fork (.fork (.fork (.leaf 0x56cd5b1) (.leaf 0xa8029f655592372fd8a66)) (.fork
      (.leaf 0xb474f6b) (.leaf 0xda5f691b4aeba0a8315624961244317cc022b04a66))) (.fork (.fork
      (.leaf 0x2ea92ae4a87) (.leaf 0x369456c8f753a58de23418c5f)) (.fork (.leaf 0x2b89a7e69b3)
      (.leaf 0xb49ad1c55c124e3040a7f)))))) (.fork (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x2b64ad5) (.leaf 0xb47d425)) (.leaf 0x368dae76b89)) (.fork (.leaf 0x2b853124c07)
      (.leaf 0x44090f82d609c8))) (.fork (.fork (.leaf 0xae14113) (.leaf 0xda5368a56994193d98dd6))
      (.fork (.leaf 0xa7d523d) (.leaf 0x2d34ae4aa173680d9c3668d8c3618c5f)))) (.fork (.fork (.fork
      (.fork (.leaf 0x4f993e4) (.leaf 0x2b57)) (.leaf 0x157a55c15665570e95)) (.fork
      (.leaf 0x15c73e1ce97) (.leaf 0x381bbb02ebcbabaa103dd4c5f3058c0f))) (.fork (.fork
      (.leaf 0x2b8f2b0ca75) (.leaf 0x57115ba2dd4adb27989db26cc9ab)) (.fork (.leaf 0x2d15569d56d)
      (.leaf 0x36813dd4b77))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x3774ddb)
      (.leaf 0x496d2582a20111)) (.leaf 0x369bb4eed1d)) (.fork (.leaf 0x10b3364cce9)
      (.leaf 0xae4ab8855892443008a75))) (.fork (.fork (.leaf 0xe9527949bd)
      (.leaf 0x381c56c94233dc8de2)) (.fork (.leaf 0x2b4b4f6d3d1) (.leaf 0xc5d)))) (.fork (.fork
      (.fork (.leaf 0xae5eb93) (.leaf 0xbacaea855d92553058a86)) (.fork (.leaf 0xa7c50ab)
      (.leaf 0xda46a0d4960c5f))) (.fork (.fork (.leaf 0xf693124b4f)
      (.leaf 0x368dbb02ebea6c557a4070f7d3dace77379cddb36a8d073374c5f3008a72)) (.fork
      (.leaf 0x2eaba7d69c7) (.leaf 0xda0d3dc3dac113))))))

/-- A part of `db8_16`. -/
def db8_16_23 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x29fca7b) (.leaf 0xb4ecc0f))
      (.leaf 0x2eb7ae3eb55)) (.fork (.leaf 0x2a013144bf7) (.leaf 0x368356c95a850694184444f6b)))
      (.fork (.fork (.leaf 0x3820e07b81ce06b818) (.leaf 0x2baaae815664f44d96)) (.fork
      (.leaf 0x13db492d1ab) (.leaf 0xb48d56a4f6d23b317cc0a29f8a7b)))) (.fork (.fork (.fork (.fork
      (.leaf 0x46b11aa) (.leaf 0x2d3aae74111)) (.leaf 0xc1a3040c062ff0b4f)) (.fork
      (.leaf 0x2ebd37b4da7) (.leaf 0xe6d55c556f4e97279c9b3))) (.fork (.fork (.leaf 0x2a192b64a6b)
      (.leaf 0xda412a04a78e953a0ccdf3180c5a2b40aca)) (.fork (.leaf 0x2b8556a5561)
      (.leaf 0xb48ed15509d417))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x3624d87)
      (.leaf 0xda36ebcb4b2b96ae4ab84ad5ea1a55d156a3774da03630c0529d4111)) (.leaf 0x3681b496d15))
      (.fork (.leaf 0x2ecb31acc1b) (.leaf 0xe08768dbb02d24b48ad1eb452ba6ae3aa08317cb6d277411d)))
      (.fork (.fork (.leaf 0xcdd26f49b3) (.leaf 0x2ea855d92553058a86)) (.fork (.leaf 0xe07d2a1)
      (.leaf 0x2a0c317cbfb)))) (.fork (.fork (.fork (.leaf 0x2a1aa862a16a852a12)
      (.leaf 0xae52b8a55912433010a74)) (.fork (.leaf 0xbad4f77)
      (.leaf 0x39b5da5d5bd445d10226d49ab))) (.fork (.fork (.leaf 0xce72d5cb43) (.leaf
      (words [0x493058ac32a1811b, 0xce95379ccdd317cc, 0x69d4224f9d3c84a6, 0x6ae4ab84ad2d5b35,
      0xda36eb7b39eba]))) (.fork (.leaf 0x2ce7a71e9bd) (.leaf
      (words [0x932fe8a8829d0a6a, 0x55a755894174f6cd, 0xe32b8aa86a9b1571, 0x1b4dad23aeaaba5a,
      0x368]))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x2ff4bfb)
      (.leaf 0x39b7ae82b9ea85811d)) (.leaf 0x3821ae76b8f)) (.fork (.leaf 0x2bab31acc07)
      (.leaf 0xe6df697da46d2eb4aad28b46ad16b452ba6a8369bd))) (.fork (.fork (.leaf 0xb4dc11d)
      (.leaf 0x2d4eb51156b49410c0)) (.fork (.leaf 0xae5d245) (.leaf 0xa7d0c5f29f8113)))) (.fork
      (.fork (.fork (.fork (.leaf 0x55c156e55b156a) (.leaf 0x0)) (.leaf 0x2ecab4eabaaa868f85))
      (.fork (.leaf 0xae2cf6d) (.leaf 0xbaf2eba2b3ca89))) (.fork (.fork (.leaf 0x2d1f2b0ca7b)
      (.leaf 0x474113)) (.fork (.leaf 0x2ebd56f5577) (.leaf
      (words [0x183010a882a10a74, 0xd0b43dd4da03658c, 0x6f557455995604f6, 0x1b4eabaaae72a01a,
      0xbaf2eb])))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x3db4f69)
      (.leaf 0xda0eeaea7f15a62a20111)) (.leaf 0x39b7b4ded2d)) (.fork (.leaf 0x29bb366cd87) (.leaf
      (words [0xa0317cc0c29d0a6a, 0x524e4328f77379cd, 0xe469f9a6cd57a4f7, 0xb48ace5ae9aba4a,
      0xe097821b4dad3])))) (.fork (.fork (.leaf 0x496ca89) (.leaf 0xb396b554f953dd)) (.fork
      (.leaf 0x2d15505d3dd) (.leaf
      (words [0x6636a8da03038c04, 0xd3c748e8f703da0f, 0x7f29f955d1427505, 0x4ae4ab8ea832a03a,
      0xea7b4ead21ae6eb9, 0xaf68cda06ecabb0a, 0xe0]))))) (.fork (.fork (.fork (.leaf 0xb46ed19)
      (.leaf 0xe09369457112a53190ad4)) (.fork (.leaf 0x2b9744150b5)
      (.leaf 0xda46d30b4a90ba317c11d))) (.fork (.fork (.leaf 0x4a7cc5f)
      (.leaf 0xda06d14a7d55663658c5f2ddcb6d)) (.fork (.leaf 0x368da8469f5)
      (.leaf 0xbb2ad34ae9956b4960c182a20111))))))

/-- A part of `db8_16`. -/
def db8_16_24 : Bank ℕ :=
  .fork db8_16_22 db8_16_23

/-- A part of `db8_16`. -/
def db8_16_25 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x29b4a6b) (.leaf 0xa864bfb))
      (.leaf 0x2d35ae96b4b)) (.fork (.leaf 0x29b3300cbf9) (.leaf 0xae22b86ae10f6b))) (.fork (.fork
      (.leaf 0x2ecabb22ec6bb12ec2) (.leaf 0x57115ba3a50d04)) (.fork (.leaf 0x3697445d0f9)
      (.leaf 0x2d2355a924e3028a7f)))) (.fork (.fork (.fork (.fork (.leaf 0x43290c843190c4)
      (.leaf 0xe080f75)) (.leaf 0x2a18a7c29c8a6827709bd)) (.fork (.leaf 0x2d27379cda1) (.leaf
      (words [0x22a18a7c29a811b, 0xcd963630c5f3030c, 0xf7124442a8f77379, 0xae22a1455b13e74,
      0xeaeb4d2d31b46aba, 0xe097821baf2])))) (.fork (.fork (.leaf 0x29f52ae4a6b)
      (.leaf 0x15a72db4ab9276c9c7)) (.fork (.leaf 0x29f5569d55d) (.leaf 0x56ecb77279c9a9)))))
      (.fork (.fork (.fork (.fork (.fork (.leaf 0x31acc65) (.leaf 0x2eca496d2582a20111))
      (.leaf 0x2ec1b4a6ce5)) (.fork (.leaf 0x2ec1317cc19) (.leaf 0xda455bc317cb6d))) (.fork (.fork
      (.leaf 0xc0b29ec9a9) (.leaf 0xbaead2aae68f7b)) (.fork (.leaf 0xbadd259)
      (.leaf 0xbad957a4968f6b3068a8a)))) (.fork (.fork (.fork (.leaf 0x29fca7ea9f8a7da9f4)
      (.leaf 0x29fea7d123b)) (.fork (.leaf 0xb4a4f7d)
      (.leaf 0xda0eba0a7e55a949692584910f6d3658c5f3068c163010a6a))) (.fork (.fork
      (.leaf 0x2ec92b6ca89) (.leaf 0xa86aa18a85aa14)) (.fork (.leaf 0x2b93a80e9b3)
      (.leaf 0xa8029b14f6d258)))))) (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x2d60b56)
      (.leaf 0x369657192a7)) (.leaf 0x3695ae96b87)) (.fork (.leaf 0x2b9f317cc07) (.leaf
      (words [0x7529d0a6626f49ab, 0xcdf317cc163010b, 0x6f53c7496123a363, 0x6ae82a10a8015c55,
      0xd31b46ad16b452ba, 0x3697da46ebabaa2])))) (.fork (.fork (.leaf 0xb39c11d)
      (.leaf 0x382ae0814233dd8de6)) (.fork (.leaf 0x2b554955241) (.leaf 0xa7d0d87317cb4f29f8113))))
      (.fork (.fork (.fork (.fork (.leaf 0x556d557) (.leaf 0x2b4d)) (.leaf 0x2ebab4aab9aa828f7b))
      (.fork (.leaf 0xa814f77) (.leaf 0x2a03a7e4a69))) (.fork (.fork (.leaf 0x2ba92b6ca75)
      (.leaf 0x56a54265090b752db4ac12adc9db)) (.fork (.leaf 0x2d2d56f556d)
      (.leaf 0x2ebcb4eabaaa7f557455995604f913db4f1d0b43dd4da43680d963050a84))))) (.fork (.fork
      (.fork (.fork (.fork (.leaf 0x37d8df4) (.leaf 0x15a7496123a3060a8829fc111))
      (.leaf 0x381db4b6d23)) (.fork (.leaf 0x15bb37acd05) (.leaf 0xbb12d34ae92a14))) (.fork (.fork
      (.leaf 0x4914a75) (.leaf 0x3798ddc)) (.fork (.leaf 0x2b8f509d3d3) (.leaf 0xadb)))) (.fork
      (.fork (.fork (.leaf 0xae9eba5) (.leaf 0xe06b68a56e929b3168aca)) (.fork (.leaf 0x2a1944650ab)
      (.leaf 0x381bda5f691b486a17a834c5f))) (.fork (.fork (.leaf 0x4914c07)
      (.leaf 0x29f53e1cc5f2ddcb6d)) (.fork (.leaf 0x3681a80e9f5) (.leaf 0x13db))))))

/-- A part of `db8_16`. -/
def db8_16_26 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x2a2ca89) (.leaf 0xda6d0fd))
      (.leaf 0x3683ae3eb87)) (.fork (.leaf 0x2a1b31a4bfb)
      (.leaf 0xda0eb98ae4eb8d569d4233dc8de2317cac3))) (.fork (.fork (.leaf 0x29f7)
      (.leaf 0x2d36b4b156c4f74d9c)) (.fork (.leaf 0x55ed259) (.leaf 0x2d34a850df536acd9a3618c5f))))
      (.fork (.fork (.fork (.fork (.leaf 0x496d255) (.leaf 0x3683569c111))
      (.leaf 0x10c842f90b442a8e77)) (.fork (.leaf 0x12a73e1ce83) (.leaf 0xa80a9f8556123a2fe0a6b)))
      (.fork (.fork (.leaf 0x2b892ae4a73) (.leaf 0x12a04440c60)) (.fork (.leaf 0x2b9b56ed561)
      (.leaf
      (words [0x3c48e8c053008a66, 0xd562505d3d349112, 0x856a00a6cd5bd569, 0x2ae32b8aae22b84a,
      0x681aeaaba6ae6eb9, 0x3])))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x3684d9d)
      (.leaf 0xe09768dda0eebcbac6d2cae9ab96ae52b8948e8d8c3060c0e2998111)) (.leaf 0x368db4b6d19))
      (.fork (.leaf 0xe8333cccdf) (.leaf 0xbb02ebab4b69bda6ccc5f2db4a7d26a4113))) (.fork (.fork
      (.leaf 0xd9329cc9b5) (.leaf 0x369657192a73198ad6)) (.fork (.leaf 0x29f550653c7)
      (.leaf 0xc67)))) (.fork (.fork (.fork (.leaf 0xae26b87) (.leaf 0xb49ad1c55c124b3040a80))
      (.fork (.leaf 0x55bd0bf) (.leaf 0xda0eeb1ba9ca85))) (.fork (.fork (.leaf 0xd9d3034b45)
      (.leaf 0xda36ec0bafaebaae92b9aa8513e74960f873df4daa3058a86)) (.fork (.leaf 0x2d23a80e9bd)
      (.leaf 0xbb2aba6ae92ba2a868c183038bfa)))))) (.fork (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x303cc0b) (.leaf 0x2ec4b4eeba6ae415c54910c182fe8a8829a8111)) (.leaf 0x3825ae96b91))
      (.fork (.leaf 0x2d1f314cc0f)
      (.leaf 0x39b7da5f691bb02ebcae1aa10a8313c73decc5f3060c042dd4b4f29989ab))) (.fork (.fork
      (.leaf 0x3819) (.leaf 0x55b13dc49310bc3670c0c29f011b)) (.fork (.leaf 0xb47524f)
      (.leaf 0x2ec0ae9aba4a83157a4f750b436a8d96317cbf829f8a68)))) (.fork (.fork (.fork
      (.leaf 0x55e5575) (.leaf 0xf743da8e81)) (.fork (.leaf 0xae64f7b)
      (.leaf 0x3691b47ea0c317cc052d649dd271c9bc))) (.fork (.fork (.leaf 0x2d2f2b3ca81)
      (.leaf 0xb772db4b4d2b6c9ab)) (.fork (.leaf 0x2b85a7e69b1) (.leaf 0x2d184f6d3c7))))) (.fork
      (.fork (.fork (.fork (.fork (.leaf 0x3df0f7a) (.leaf 0xda595c6)) (.leaf 0x369bbb0eea9))
      (.fork (.leaf 0x2b85376cd93) (.leaf
      (words [0x97317cc1629a8113, 0xd3d34960de736a8d, 0xe3ab8ca852a104f9, 0xbaa2d34ae72b94a,
      0xe096ec])))) (.fork (.fork (.leaf 0x13e72a1c9dd) (.leaf 0x3dd8f6c)) (.fork (.leaf 0xb4a53db)
      (.leaf 0xb4d2d0c9a9)))) (.fork (.fork (.fork (.leaf 0xb4c6d2b)
      (.leaf 0x2b50aca27909db26f09b2)) (.fork (.leaf 0x2d1543f50bf) (.leaf 0x3691317c11d))) (.fork
      (.fork (.leaf 0x13db302cb6b) (.leaf 0x3681b452b84a7d4c5f2ddcb6d)) (.fork
      (.leaf 0x369ba85e9f5) (.leaf 0x29f49dd))))))

/-- A part of `db8_16`. -/
def db8_16_27 : Bank ℕ :=
  .fork db8_16_25 db8_16_26

/-- A part of `db8_16`. -/
def db8_16_28 : Bank ℕ :=
  .fork db8_16_24 db8_16_27

/-- A part of `db8_16`. -/
def db8_16_29 : Bank ℕ :=
  .fork db8_16_21 db8_16_28

/-- A part of `db8_16`. -/
def db8_16_30 : Bank ℕ :=
  .fork db8_16_14 db8_16_29

/-- A part of `db8_16`. -/
def db8_16_31 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x47011a) (.leaf 0xa864a6b))
      (.leaf 0x381da836a03)) (.fork (.leaf 0x1417311cb6b) (.leaf 0xbb02eba37b4da7317cb4526d49a9)))
      (.fork (.fork (.leaf 0x2d3ab4e2d36b4d2d32) (.leaf 0xada2b409db)) (.fork (.leaf 0x2d1f441d0bf)
      (.leaf 0x3691ba9ea00569cc5f)))) (.fork (.fork (.fork (.fork (.leaf 0x407101a)
      (.leaf 0x2a1a4964da03630c0629d4111)) (.leaf 0x381bbb06eaf)) (.fork (.leaf 0x2b8f3794d93)
      (.leaf 0x2a0f317cbf629989ab))) (.fork (.fork (.leaf 0x14212b049db) (.leaf 0x369ada40f6c))
      (.fork (.leaf 0x2ea7505d3e5) (.leaf 0x2ec9b456a033010a74))))) (.fork (.fork (.fork (.fork
      (.fork (.leaf 0x3044c0d)
      (.leaf 0xda06ecabb12eaebab2d1eb472ba6a7d55c5569d422505d25b3ddcde72a20111))
      (.leaf 0x39b7ae9eb9d)) (.fork (.leaf 0x2d2f3184c0f)
      (.leaf 0xe6df697da46d2eb4aad28b46ad14ae82b9eae62a0d))) (.fork (.fork (.leaf 0xb4526d49ab)
      (.leaf 0x157049410c03680c102a0011d)) (.fork (.leaf 0xb47d24d) (.leaf 0xb465417317ca7e))))
      (.fork (.fork (.fork (.leaf 0x55ed577) (.leaf 0xf763db0e83)) (.fork (.leaf 0xb454f67) (.leaf
      (words [0xc129f8a7b29a8a67, 0x93c74910c5f3008a, 0xe829b355d156a558, 0x6b4c2d19aea2ba2a,
      0x3697da46d3])))) (.fork (.fork (.leaf 0x2d392b64a7f) (.leaf 0x317cc472db4b4d)) (.fork
      (.leaf 0x2b8da7d69b1) (.leaf 0x29b34f6d3c9)))))) (.fork (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x2b3cacb) (.leaf 0xae85247)) (.leaf 0x368dae66b85)) (.fork (.leaf 0x2b4d3034c03)
      (.leaf 0x39b7da5f683b4daba656c8f75317cac3))) (.fork (.fork (.leaf 0x2a13)
      (.leaf 0x2ec6baf15764f9cda6)) (.fork (.leaf 0x29c7495d239) (.leaf 0xda06d23b464c0d)))) (.fork
      (.fork (.fork (.fork (.leaf 0x4aa92a84a992a4) (.leaf 0x3694ae14111))
      (.leaf 0x125a494124648f0e81)) (.fork (.leaf 0x5094f75)
      (.leaf 0xe06eeafa842a0da804f75317cc0f))) (.fork (.fork (.leaf 0x2b8f2b0ca71)
      (.leaf 0x3820da40c5f)) (.fork (.leaf 0x2b9956f5567)
      (.leaf 0xe093694ae4ab88a856a0055892a7491123a364ccdd2fd8b772d64a8829f89a9))))) (.fork (.fork
      (.fork (.fork (.fork (.leaf 0x36acda7) (.leaf 0x29fd496d2582a20111)) (.leaf 0x369bb4d6d15))
      (.fork (.leaf 0xf7b37accdd) (.leaf 0x2a20a7e29d0a6a))) (.fork (.fork (.leaf 0xda72a1c9b5)
      (.leaf 0xbaf15764f9cda6)) (.fork (.leaf 0x29f950653c9) (.leaf 0x12ab)))) (.fork (.fork (.fork
      (.leaf 0xae36b89) (.leaf 0xb492d1a55b924d3038a7e)) (.fork (.leaf 0x55e50cb)
      (.leaf 0xe077691da0eeb1b47ad1ab45ad14ae82a0da6f4f75))) (.fork (.fork (.leaf 0xe772d5cb4d)
      (.leaf 0xe097821da6f681bb06d2ab396ba6ae10f873df4f6b)) (.fork (.leaf 0x2d31a8269bd)
      (.leaf 0xbb2aec2aeaaba6ae92ba2ad56a1a3008a7229a89a9))))))

/-- A part of `db8_16`. -/
def db8_16_32 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x29dca71) (.leaf 0xae7cc05))
      (.leaf 0x2eafae3eb55)) (.fork (.leaf 0x29c7305cbf9) (.leaf 0xae32b88ae1ab84))) (.fork (.fork
      (.leaf 0xda37689) (.leaf 0x2a16a8315584f1cd88)) (.fork (.leaf 0x38254455101)
      (.leaf 0x2b89a8069f5505cda0317cc1929a811b)))) (.fork (.fork (.fork (.fork (.leaf 0x432d0c9)
      (.leaf 0xe06ed1e55a8de73684111)) (.leaf 0xa8829f8a7429a89bf)) (.fork (.leaf 0x2d453814da1)
      (.leaf
      (words [0x7a29d0a6a279c9ab, 0x10aa3680c5f2dd4a, 0x6f55744f6d24e42d, 0xea8229faa7d15c55,
      0xebab4c2d23ae82a0, 0x3697da46])))) (.fork (.fork (.leaf 0x2a0f2b3ca6b)
      (.leaf 0x569cb772db4b4d276c9ab)) (.fork (.leaf 0x2a0d56f5559)
      (.leaf 0x3683b48d427505d24f3dc8b77))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x31acc69)
      (.leaf 0xe09368cda06eb6bac6d3aae16a16a7e55c5569d427505d23a3ddcc182a20111))
      (.leaf 0x2ec5b4d6ce5)) (.fork (.leaf 0x2ec331acc19) (.leaf 0x39b7571d5bb2d149e726f49a9)))
      (.fork (.fork (.leaf 0xc172a1c9ab) (.leaf 0xb4daba6a858f87)) (.fork (.leaf 0x2ebb4a6d255)
      (.leaf
      (words [0x43008bfa29d09a9, 0x8d8c3620d86317cc, 0x5d95584f753d242a, 0x8b4b2d16ae9ea145,
      0x2ea]))))) (.fork (.fork (.fork (.leaf 0xa80ea01) (.leaf 0xae4ab8855892413008a72)) (.fork
      (.leaf 0xbab4f6b) (.leaf 0x15b13144ac1))) (.fork (.fork (.leaf 0x2ecb2b6ca8b)
      (.leaf 0xbb02ebebaf2eba)) (.fork (.leaf 0x2ba3a85e9b1) (.leaf 0x3068c103018bfc)))))) (.fork
      (.fork (.fork (.fork (.fork (.fork (.leaf 0x2ddcb75) (.leaf 0xb4ead3055c0da0))
      (.leaf 0x369baeaeb8d)) (.fork (.leaf 0x2ba931a4c05) (.leaf 0x2d26b48ad21b47ab8f317cb6d)))
      (.fork (.fork (.leaf 0xb47c11b) (.leaf 0xe09b81c56c94273dc8de2)) (.fork (.leaf 0xae15243)
      (.leaf
      (words [0x7d29a8a6826a4113, 0xd96317cc0d2fe0a, 0x5613db42f8daa368, 0xbb4d2d30b4b6a145,
      0x39b5bb02eb]))))) (.fork (.fork (.fork (.fork (.leaf 0x558d561) (.leaf 0x2ce6))
      (.leaf 0x2ebab4aab9aa828f7d)) (.fork (.leaf 0xa824f7d) (.leaf 0x381cda47681317cac0))) (.fork
      (.fork (.leaf 0x2bab2b6ca77) (.leaf 0x9c926fc9b5)) (.fork (.leaf 0x2ea7569d575)
      (.leaf 0xa7f155c3dd4bfc2fe0bf6))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x3a58e94)
      (.leaf 0x29fc496924f48f0c192a20111)) (.leaf 0x382bb4ded1f)) (.fork (.leaf 0x15c737dcd07)
      (.leaf 0x2ecb55e90ca36a8c5f))) (.fork (.fork (.leaf 0x493ca7f) (.leaf 0x129b3df4e8337d4deb))
      (.fork (.leaf 0x2ce54f953db) (.leaf 0xacd)))) (.fork (.fork (.fork (.leaf 0xaeaeba7)
      (.leaf 0xe06b68a56e929d3168aca)) (.fork (.leaf 0x2b8543f50b3) (.leaf 0xda46d21a834c5f)))
      (.fork (.fork (.leaf 0x493cc11) (.leaf 0xda06d23b464a7d)) (.fork (.leaf 0x3683a8069f5)
      (.leaf 0x2d3ba85d56b48ecc1829d4111))))))

/-- A part of `db8_16`. -/
def db8_16_33 : Bank ℕ :=
  .fork db8_16_31 db8_16_32

/-- A part of `db8_16`. -/
def db8_16_34 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x27989e4) (.leaf 0xbb2ca89))
      (.leaf 0x2d19ae26b4d)) (.fork (.leaf 0x15753054b75) (.leaf
      (words [0xa03658c5f2fe0a68, 0x53c843210b436a8d, 0x822a04a7e95584f7, 0x2b47aba6ae92a0ca,
      0x821bb12d36b492d2, 0xe097])))) (.fork (.fork (.leaf 0xbadeeb5)
      (.leaf 0x3198c5c2dd8b6d2d38b44)) (.fork (.leaf 0x2eaf441d0c9) (.leaf 0xda46d3056c8c5f))))
      (.fork (.fork (.fork (.fork (.leaf 0x42dd0b5) (.leaf 0x2ba1ae70d962a20111))
      (.leaf 0x382bbb16eaf)) (.fork (.leaf 0x2d15376cd9b) (.leaf
      (words [0x7429c0a6b26ac113, 0xcc183000b7529e8a, 0x320ddd36a8da0317, 0xd55d156c55813db4,
      0x9f4a6f69b357155b, 0xaab94ae2aa06a7ea, 0x3697bb02d30b4])))) (.fork (.fork
      (.leaf 0x15b32b0c9e7) (.leaf 0xe813190c5a2db4ad62b309e6276c9c9)) (.fork (.leaf 0x29bb55ad557)
      (.leaf 0x569d417311c9ab))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x3184c5b)
      (.leaf 0xbaa4c493068c182ae4a8a2a209a9)) (.leaf 0x2eb5b47ece5)) (.fork (.leaf 0x2d3b31acc11)
      (.leaf 0xda47683b48ad21a84556c4938c5f3060c042d34a8829d09bd))) (.fork (.fork
      (.leaf 0xb77279c9ab) (.leaf 0xa862a0ea8129faa7c29e6a7729d2a06a68a93ea36a55692392fe8a6a))
      (.fork (.leaf 0xbaad259) (.leaf 0x317ca7e)))) (.fork (.fork (.fork (.leaf 0x57195c4)
      (.leaf 0xa81a9fc55712372ff0a6c)) (.fork (.leaf 0xb47cf77)
      (.leaf 0x2d30ae82a10a830c5f3038c04))) (.fork (.fork (.leaf 0x2ebf2b3ca89)
      (.leaf 0x2ea855d92583058a86)) (.fork (.leaf 0x2b8fa80e9b1) (.leaf 0xae9aba4ae88a75))))))
      (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x2b6cad7) (.leaf 0xe0695ba))
      (.leaf 0x3695aea6b85)) (.fork (.leaf 0x2b93314cc03) (.leaf 0xae3cc5f2db4ac3))) (.fork (.fork
      (.leaf 0xae6c111) (.leaf 0xda5368a569941d3d98dd6)) (.fork (.leaf 0xa81d23b)
      (.leaf 0x29f9a6cd4193dac113)))) (.fork (.fork (.fork (.fork (.leaf 0x5075419) (.leaf 0x11a))
      (.leaf 0x157a55c15665570e97)) (.fork (.leaf 0xa7d4f6d)
      (.leaf 0xe06ea1aa8429f84f1d0fc317ca6b))) (.fork (.fork (.leaf 0x2b9f2b44a75)
      (.leaf 0xda515a63d98de5)) (.fork (.leaf 0x2d1f56cd56b) (.leaf 0x2ba929c8a70))))) (.fork
      (.fork (.fork (.fork (.fork (.leaf 0x379cde1) (.leaf 0x4969250491923c))
      (.leaf 0x381fb4aed1f)) (.fork (.leaf 0x5074ddb) (.leaf 0x2d1cb46ad14b396b89505d3d3))) (.fork
      (.fork (.leaf 0x101b276c9c7) (.leaf 0xbb59579)) (.fork (.leaf 0x2b574f9d3d3)
      (.leaf 0x381f)))) (.fork (.fork (.fork (.leaf 0xae86b9b) (.leaf 0xbacaea855d92573058a86))
      (.fork (.leaf 0x29f543f50ab) (.leaf 0xda46ce5ae86a0da6f50be317cbf629c0a6b))) (.fork (.fork
      (.leaf 0x101d2db4b59) (.leaf 0xc533124b77)) (.fork (.leaf 0x2eb1a8069c5)
      (.leaf 0xbb12bab4f70113))))))

/-- A part of `db8_16`. -/
def db8_16_35 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x2a04a7d) (.leaf 0xbb24c1b))
      (.leaf 0x2ebdae76b57)) (.fork (.leaf 0x2a0f3184bfb)
      (.leaf 0x3683b47aba6ae12a1056c8f75317cac3))) (.fork (.fork (.leaf 0xe08781d)
      (.leaf 0x2baaae815664f4cd96)) (.fork (.leaf 0x557523b) (.leaf 0xaea2ba2ae70d97317c113))))
      (.fork (.fork (.fork (.fork (.leaf 0x49192444909240) (.leaf 0x381bb4869f9509d4173058111))
      (.leaf 0xdaa3680d963630cdd)) (.fork (.leaf 0x39b537d4deb) (.leaf 0xa85cc5f2db4a75))) (.fork
      (.fork (.leaf 0x2a192b64a6d) (.leaf 0x2d1450653e74f74f6b)) (.fork (.leaf 0x2b85569d567)
      (.leaf 0xbb2aec2aeaaba6ae8ab553018c0229f8a7629d0a7229a89a9))))) (.fork (.fork (.fork (.fork
      (.fork (.leaf 0x364cd91) (.leaf
      (words [0x882a10a7e29a8111, 0xd8c3144c0e2b04a, 0x5a925b42f8ddd368, 0x6a81aa0455d15705,
      0xb96ae52b84a86aa1, 0x9768dbaf2eb1b4b2, 0xe0]))) (.leaf 0x3681b486d17)) (.fork
      (.leaf 0x3689317cc47) (.leaf 0x2d26b492d22b47ad14317cb6d))) (.fork (.fork
      (.leaf 0xce927249b5) (.leaf 0x2ea855d925b3058a86)) (.fork (.leaf 0x29b34f4d3c9)
      (.leaf 0x2d144f74c5f)))) (.fork (.fork (.fork (.leaf 0xa866a17)
      (.leaf 0xae42b8655812473000a70)) (.fork (.leaf 0x39b73e1cf7d)
      (.leaf 0x3691b4dad30a8353c7317ca7e299c111))) (.fork (.fork (.leaf 0xd072ddcb45)
      (.leaf 0x3825e08769bda06eb1b4dad22b452ce5ae1a9b3505cf873dacde72db49dd)) (.fork
      (.leaf 0x2d19a7d69bb) (.leaf 0xa6c53dc)))))) (.fork (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x3014c01) (.leaf 0x3824da515c4)) (.leaf 0x3821ae66b93)) (.fork (.leaf 0x2d193124c0d)
      (.leaf 0xe6ded36ae82b9aae62a0da6cd5604f44c5f3010b4329c09ab))) (.fork (.fork (.leaf 0x2eb9)
      (.leaf 0x557123c42b0d8c2ff0a6c)) (.fork (.leaf 0x2ba54a95241) (.leaf 0xc5f29f8113)))) (.fork
      (.fork (.fork (.leaf 0x55c556b) (.leaf 0x2ecab4eabaaa868f87)) (.fork (.leaf 0xae3cf73)
      (.leaf 0xcdd2dac9dd27249bf))) (.fork (.fork (.leaf 0x2d1f2b0ca7f) (.leaf 0xad5d4213dd4111))
      (.fork (.leaf 0x39b557155bb) (.leaf 0x2d18aeaaba64f6cf75))))) (.fork (.fork (.fork (.fork
      (.fork (.leaf 0x3dd4f71) (.leaf 0xbb169fc4960c182a20111)) (.leaf 0x3681babeea9)) (.fork
      (.leaf 0x29f5376cd8d) (.leaf 0x2d24b48ad1e55e93dd317cb6d))) (.fork (.fork
      (.leaf 0x13c7299c9db) (.leaf 0xbb295794f9cda5)) (.fork (.leaf 0x2d2150853db)
      (.leaf 0xda055c556cd5a7505d2a73a54b6d276c9b3)))) (.fork (.fork (.fork (.leaf 0xb48ed21)
      (.leaf 0xe09369457112a73190ad4)) (.fork (.leaf 0x2ba9446d0b5)
      (.leaf 0xda46d2ba7e50be317c11d))) (.fork (.fork (.leaf 0x4aacc69)
      (.leaf 0x2b9f317cc0229c89a9)) (.fork (.leaf 0x3691a8469fd) (.leaf 0x2a10a83aa0c))))))

/-- A part of `db8_16`. -/
def db8_16_36 : Bank ℕ :=
  .fork db8_16_34 db8_16_35

/-- A part of `db8_16`. -/
def db8_16_37 : Bank ℕ :=
  .fork db8_16_33 db8_16_36

/-- A part of `db8_16`. -/
def db8_16_38 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x26f89bc) (.leaf 0xae84a77))
      (.leaf 0x2ce5ad56b4b)) (.fork (.leaf 0x15592fe4b77) (.leaf 0xda6eec4b4dad34ae9aba4ae10f6b)))
      (.fork (.fork (.leaf 0x2eacbaaaea8ba9aea4) (.leaf 0x3198c5c2dd8b6b2d38b44)) (.fork
      (.leaf 0x2d39446d0bf) (.leaf 0xda46ea7317cac1)))) (.fork (.fork (.fork (.fork
      (.leaf 0x42b50ab) (.leaf 0x12593038bfa29d4111)) (.leaf 0x3821baeeeaf)) (.fork
      (.leaf 0x2ba537d4d91) (.leaf 0x2d37b4c2d28b48d5c556f556a4938d9b2dd4acf29fca7a279c9ab)))
      (.fork (.fork (.leaf 0x15772a1c9e7) (.leaf 0x39e4b6d2d649db)) (.fork (.leaf 0x2eaf50953e7)
      (.leaf 0xb456ce555d92543010a89))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x306cc19)
      (.leaf 0x381bb4b2d1cb45957055a924e3028a7f)) (.leaf 0x2eafb47ece5)) (.fork
      (.leaf 0x2d3931a4c0f) (.leaf
      (words [0x8629e89dc26f49ab, 0x4b752d34a8a2a20a, 0x17cc1a3054c0a301, 0xd4f9d24e4320e793,
      0xd21b452ce5ae395b, 0x2ebbba9ad24b48a, 0xe6df683bb])))) (.fork (.fork (.leaf 0xb5927249ab)
      (.leaf 0x15b050811003dc0de03140ac0)) (.fork (.leaf 0x2d314a85251) (.leaf 0x1417317ca7e))))
      (.fork (.fork (.fork (.leaf 0x56c95b0) (.leaf 0x142650711ad)) (.fork (.leaf 0xb46cf6d)
      (.leaf 0xda0d5b3569cc53))) (.fork (.fork (.leaf 0x2ea72adca85)
      (.leaf 0xda555b256a0f683788c5f)) (.fork (.leaf 0x2b87a7d69b3)
      (.leaf 0x2eaeae3aa034f6c113)))))) (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x2b44acf)
      (.leaf 0xb39d3e7)) (.leaf 0x3691ae76b85)) (.fork (.leaf 0x2b853124c05)
      (.leaf 0xb4bcc5f3030c0a))) (.fork (.fork (.leaf 0xae1c111) (.leaf 0x369ada414173db0ddc))
      (.fork (.leaf 0xa7f523b) (.leaf 0x2d34ae4aa173694da03670d923630c5f)))) (.fork (.fork (.fork
      (.fork (.leaf 0x4f753db) (.leaf 0x112)) (.leaf 0x157655b15625560e95)) (.fork
      (.leaf 0x15c53e14e95) (.leaf 0xbaf2eba317cc19))) (.fork (.fork (.leaf 0x2b8f2b04a75)
      (.leaf 0x311cab9279c9ab)) (.fork (.leaf 0x2d17569d56b) (.leaf 0x36813dd4c47))))) (.fork
      (.fork (.fork (.fork (.fork (.leaf 0x3774dd9) (.leaf 0x15a6496d2582a20111))
      (.leaf 0x369bb4ced19)) (.fork (.leaf 0x101333ccce9) (.leaf
      (words [0xfa2fe0a6a29a0113, 0x8daa3680d96317cb, 0x5613e74f4d3c842f, 0xae82a14a8129fa5,
      0x2ec])))) (.fork (.fork (.leaf 0xe7927249bf) (.leaf 0x3694569941d3d98dd6)) (.fork
      (.leaf 0xa8253c9) (.leaf 0xc5b)))) (.fork (.fork (.fork (.leaf 0xae5eb91)
      (.leaf 0xb48ad1855b12513030a7c)) (.fork (.leaf 0xa79d0ab) (.leaf 0x2d29))) (.fork (.fork
      (.leaf 0xf67311cb4d) (.leaf 0x2d1543f50cb42d101c39dcddb36a8da63658cdd)) (.fork
      (.leaf 0x2ea9a7e69c7) (.leaf 0x3681badaea8))))))

/-- A part of `db8_16`. -/
def db8_16_39 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x2a00a7e29f0a7a) (.leaf 0xb4e4c0f))
      (.leaf 0x2eb1ae46b55)) (.fork (.leaf 0x29f53124bfd)
      (.leaf 0x3683baeed31ae9aa1056c8f75317cac3))) (.fork (.fork (.leaf 0xda6f697)
      (.leaf 0x2ba6ae715624f44d92)) (.fork (.leaf 0x13d3490d1ad) (.leaf 0x2d2355a924e3028a7a))))
      (.fork (.fork (.fork (.fork (.leaf 0x44691184459114) (.leaf 0x2b9da858111))
      (.leaf 0xc183038c042fe8b4f)) (.fork (.leaf 0x2eb7379cdab) (.leaf 0x2d1e317cb6d))) (.fork
      (.fork (.leaf 0x2a112b44a6d) (.leaf 0x36904a6ce9533c4cdf3180c5a2b40aca)) (.fork
      (.leaf 0x2b5755dd563) (.leaf 0xda0ed23509d417493cf72))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x3418d04) (.leaf 0x368dbaf2d2cae5ab89a86957455a93c74910d8c3018a75))
      (.leaf 0x3681b48ed15)) (.fork (.leaf 0x2ec931a4c1b)
      (.leaf 0x3690da36d26b48ad21b4515bb4938c5f2db49db))) (.fork (.fork (.leaf 0xc532b0c9ab)
      (.leaf 0x2a00555923d2fd8a66)) (.fork (.leaf 0xda252a1) (.leaf 0xbb02d1455e8c5f)))) (.fork
      (.fork (.fork (.leaf 0xa846a0d) (.leaf 0xae4ab8855892433008a72)) (.fork (.leaf 0xbad4f75)
      (.leaf 0x3691a8312584910c5f))) (.fork (.fork (.leaf 0xcdf2d3cb45) (.leaf
      (words [0xdb3374c5f3124ac3, 0xd3c83dace95379cd, 0x80d5b3569d3e74f4, 0x7ae9ab92ae12b4ba,
      0xda36eb]))) (.fork (.leaf 0x2ce5a7169bb) (.leaf 0xae4ab8855892443014a72)))))) (.fork (.fork
      (.fork (.fork (.fork (.fork (.leaf 0x2ff4bf9) (.leaf 0x36945698f66)) (.leaf 0x3821ae6eb8f))
      (.fork (.leaf 0x2ba931a4c07) (.leaf 0xda055ba317cb6d))) (.fork (.fork (.leaf 0xb4cc11b)
      (.leaf 0x2bb6aeb1565)) (.fork (.leaf 0xae3d243)
      (.leaf 0x39b5b4d2a143680d933630c5f2d149b526a4113)))) (.fork (.fork (.fork (.fork
      (.leaf 0x559d563) (.leaf 0x29c4)) (.leaf 0x2ec6b4daba6a858f85)) (.fork (.leaf 0xae2cf6b)
      (.leaf 0xb752d349a9))) (.fork (.fork (.leaf 0x2d192ae4a7d) (.leaf 0xe076eb1ae6cf75)) (.fork
      (.leaf 0x2ebb56ed575) (.leaf 0xa7f155c3dd4a6b))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x3dacf69) (.leaf 0x3683babad1fa7f15a62a20111)) (.leaf 0x39b5b4d6d2b)) (.fork
      (.leaf 0xa06cd8d) (.leaf 0xe096eb1b4dad30b48ace5ae9aba4ae469f9a6cd3dd4938da03030a7c))) (.fork
      (.fork (.leaf 0x4964a8b) (.leaf 0xb3969c54f953dd)) (.fork (.leaf 0x2d17505d3db)
      (.leaf 0xe0aeecab4ead21ae6eb94ae4ab8ea832a06a7f1574509d23a3dc0bfb)))) (.fork (.fork (.fork
      (.leaf 0xb476d17) (.leaf 0xe07368c56f12a13170acc)) (.fork (.leaf 0x2b8f441d0b5)
      (.leaf 0x3691b4c2d2aa8590ba317c11d))) (.fork (.fork (.leaf 0x496cc19)
      (.leaf 0xb466a02a8069f55598d963374c5f2ddcb6d)) (.fork (.leaf 0x368da83e9f5)
      (.leaf 0xae150b6))))))

/-- A part of `db8_16`. -/
def db8_16_40 : Bank ℕ :=
  .fork db8_16_38 db8_16_39

/-- A part of `db8_16`. -/
def db8_16_41 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x29aca69) (.leaf 0xa844bfd))
      (.leaf 0x2d2dae76b4d)) (.fork (.leaf 0x15b3314cb77) (.leaf 0xda04c5f2ddcb6d))) (.fork (.fork
      (.leaf 0xbb06ebd) (.leaf 0x12aa4a811ad)) (.fork (.leaf 0x369144450fd)
      (.leaf 0x3691a840c5f)))) (.fork (.fork (.fork (.fork (.leaf 0x43050bf) (.leaf 0x2b8d4910111))
      (.leaf 0x381dda37683)) (.fork (.leaf 0x2d1f3794da1) (.leaf
      (words [0xc2a24a8629f011b, 0xcde73658d8c317cc, 0xf9d3dc42d10aa3dd, 0xcb4d2d31b46956c4,
      0xe096eb])))) (.fork (.fork (.leaf 0x29f92ae4a69) (.leaf 0xb572d34b43)) (.fork
      (.leaf 0x29f5569d55b) (.leaf 0xda0d5b32ddc9a9))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x31a4c65) (.leaf 0xbb295a7496d2582a20111)) (.leaf 0x2ebbb4aece5)) (.fork
      (.leaf 0x2ebf317cc19) (.leaf 0xb49ad24b48ad1eb4515bd317cb6d))) (.fork (.fork
      (.leaf 0xc0329cc9ab) (.leaf 0x2d22ae4aa025088f77)) (.fork (.leaf 0xbabd257)
      (.leaf 0x55d956c5589558)))) (.fork (.fork (.fork (.leaf 0xa71a9c4)
      (.leaf 0xa81a9fc55712392ff0a6c)) (.fork (.leaf 0xb4a4f7b)
      (.leaf 0xda5f691ae82a0c4961244317ca66))) (.fork (.fork (.leaf 0x2ec92b64a89)
      (.leaf 0xa842a0ea832a08)) (.fork (.leaf 0x2b8fa8069b3) (.leaf 0xa8029b14f6d23b)))))) (.fork
      (.fork (.fork (.fork (.fork (.fork (.leaf 0x2d3cb4d) (.leaf 0xe09369457112a7))
      (.leaf 0x369bae9eb85)) (.fork (.leaf 0x2ba1317cc05) (.leaf 0x2a00555923a2fd8a66))) (.fork
      (.fork (.leaf 0xaeb4113) (.leaf 0xe09b81c56c94233dc8de2)) (.fork (.leaf 0x2b4d4935243)
      (.leaf 0xae1e9f4317cb4f29f8113)))) (.fork (.fork (.fork (.fork (.leaf 0x5565557)
      (.leaf 0x13c6)) (.leaf 0xbacad22ae4aa025088f77)) (.fork (.leaf 0xa814f75)
      (.leaf 0x2b574f9d2574919244))) (.fork (.fork (.leaf 0x2ba92b64a75) (.leaf 0x9c726f49b3))
      (.fork (.leaf 0x2d2b56ed56b) (.leaf 0xb4e9574558155d4f6d0c842d0da0))))) (.fork (.fork (.fork
      (.fork (.fork (.leaf 0x37b0dea) (.leaf 0xda069fc569d2582a20111)) (.leaf 0x381bb4a6d23))
      (.fork (.leaf 0x1577369cd07) (.leaf 0x55e9570559955c))) (.fork (.fork (.leaf 0x48f4a6b)
      (.leaf 0x3838e04)) (.fork (.leaf 0x2b8f508d3d1) (.leaf 0xad7)))) (.fork (.fork (.fork
      (.leaf 0x2baaaea2ba6ae92ba2) (.leaf 0xbacaea855d925b3058a86)) (.fork (.leaf 0x2a17445d0a9)
      (.leaf 0x3697da46d21ae9eba0a834c5f))) (.fork (.fork (.leaf 0x4914c05) (.leaf 0xf873df4cdf))
      (.fork (.leaf 0x2ec5a8569c5) (.leaf 0x13dc))))))

/-- A part of `db8_16`. -/
def db8_16_42 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x2a24a87) (.leaf 0xb4ed0c1))
      (.leaf 0x3681ae46b87)) (.fork (.leaf 0x2a1931a4bfb) (.leaf 0xe076ec1ae68f75))) (.fork (.fork
      (.leaf 0xa6ec11b) (.leaf 0x2d34b4a956a4f74d9a)) (.fork (.leaf 0x55e525b)
      (.leaf 0x3690d9a3640d86)))) (.fork (.fork (.fork (.fork (.leaf 0x49692584959254)
      (.leaf 0xda6c111)) (.leaf 0x43190bc42c90a84070e77)) (.fork (.leaf 0x129d3df4e83)
      (.leaf 0xae7cc5f3008c00))) (.fork (.fork (.leaf 0x2b872adca71) (.leaf 0x382ada692a84a98c69))
      (.fork (.leaf 0x2b8f56cd567)
      (.leaf 0x3681ae4ab88a8555c5569d562505d3d34f1d2464911237364cc022db49db))))) (.fork (.fork
      (.fork (.fork (.fork (.leaf 0x3684d9b) (.leaf 0xbb2eeaeae9d25b2a20111))
      (.leaf 0x368db4c6d15)) (.fork (.leaf 0xe8133c4cdd)
      (.leaf 0xe6d7825e086ec1bad2eaeb4dad34b4aaba6))) (.fork (.fork (.leaf 0xd9129c49b3)
      (.leaf 0x369657192a53198ad6)) (.fork (.leaf 0x29c74f9d3c9) (.leaf 0xc65)))) (.fork (.fork
      (.fork (.leaf 0x2b8cae2ab88ae1ab84) (.leaf 0xb492d1a55b924b3038a7e)) (.fork (.leaf 0x559d0b5)
      (.leaf 0x3697bac6d36b466ce5ae32b86a8429b34f1d0fc2fd8a66))) (.fork (.fork (.leaf 0xd9b302cb43)
      (.leaf 0x2ebf317cc162a189a9)) (.fork (.leaf 0x2d21a8069bb)
      (.leaf 0x2ecabad2eaaae9aba2ad553e7495ca8829f8a6a)))))) (.fork (.fork (.fork (.fork (.fork
      (.fork (.leaf 0x3040c0e3030c0a) (.leaf 0x3695bb2aba6496d2582a20111)) (.leaf 0x382bae9eb8f))
      (.fork (.leaf 0x2d23314cc0d)
      (.leaf 0xbb02ebcba9ad22b486d14ae3a9bd56f524e317cc183010b6d2d3ca88))) (.fork (.fork
      (.leaf 0x3693) (.leaf 0x156649190b63658c0629d8113)) (.fork (.leaf 0xb45524d)
      (.leaf 0x2d19ae11417317ca7e)))) (.fork (.fork (.fork (.leaf 0x55dd575) (.leaf 0xde63770cf3))
      (.fork (.leaf 0xae5cf75) (.leaf 0xb592d14acf2b049dd271c9bc))) (.fork (.fork
      (.leaf 0x2d312b3ca7f) (.leaf 0x368356a4ab9)) (.fork (.leaf 0x2b57a71e9b3)
      (.leaf 0xb4629fd4f6d3c7))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x3ddcf75)
      (.leaf 0xaead2582a20111)) (.leaf 0x369bbb0eea7)) (.fork (.leaf 0x2b4b366cd91)
      (.leaf 0x2d23509141a50613dd))) (.fork (.fork (.leaf 0x13dd29f49dd) (.leaf 0x31a8c60)) (.fork
      (.leaf 0x2d23508d3dd) (.leaf 0x3681a85aa0057155b3569d4174f9d3c74a9d23a369ca8729f8a74))))
      (.fork (.fork (.fork (.leaf 0xb4b6d2b) (.leaf 0xe09b69657192ab3198ad6)) (.fork
      (.leaf 0x2d1543f50bd) (.leaf 0xda46b93317c11d))) (.fork (.fork (.leaf 0x13d3300cb6d)
      (.leaf 0x3681b4669f5317cb772db411d)) (.fork (.leaf 0x369ba8569f5) (.leaf 0x3820e07381a))))))

/-- A part of `db8_16`. -/
def db8_16_43 : Bank ℕ :=
  .fork db8_16_41 db8_16_42

/-- A part of `db8_16`. -/
def db8_16_44 : Bank ℕ :=
  .fork db8_16_40 db8_16_43

/-- A part of `db8_16`. -/
def db8_16_45 : Bank ℕ :=
  .fork db8_16_37 db8_16_44

/-- A part of `db8_16`. -/
def db8_16_46 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x26d09b2) (.leaf 0xa864a6d))
      (.leaf 0x3825a856a01)) (.fork (.leaf 0x1423314cb6d)
      (.leaf 0x368dbb16b84a80e9f9a6f55b3569ccdd317cb6d2b0cab92774113))) (.fork (.fork
      (.leaf 0xb4eed35) (.leaf 0xad82b389dd)) (.fork (.leaf 0x2d3144450c1)
      (.leaf 0xda46ea756c8c5f)))) (.fork (.fork (.fork (.fork (.leaf 0x42ad0a9)
      (.leaf 0xda36ebcb4ae9faa7d0ddd3698da43670d8d)) (.leaf 0x381dbb06eaf)) (.fork
      (.leaf 0x2b97379cd97) (.leaf 0x55d156a5581556))) (.fork (.fork (.leaf 0x1557299c9e5)
      (.leaf 0xe8139dccdd)) (.fork (.leaf 0x2eaf508d3e5) (.leaf 0xb48ad15b39557b4f6d2a7))))) (.fork
      (.fork (.fork (.fork (.fork (.leaf 0x3068c183058c14) (.leaf 0xbb2aba6496d2582a20111))
      (.leaf 0x2ea9b456ce5)) (.fork (.leaf 0x2d2f317cc11)
      (.leaf 0xbb02ebcba9ad22b486d14ae395bd4f9d24e317cc183054b6d2d3ca8a2a20a86))) (.fork (.fork
      (.leaf 0xb4f26fc9ab) (.leaf 0x55e925a4328daa3068a8a)) (.fork (.leaf 0xb47d251)
      (.leaf 0xae11417317ca7e)))) (.fork (.fork (.fork (.leaf 0x56a15a6)
      (.leaf 0x110243e10132d609c8)) (.fork (.leaf 0xb454f6d)
      (.leaf 0x3691b47ea0c4910c5f3014a7e29989c7))) (.fork (.fork (.leaf 0x2d3b2b64a7f)
      (.leaf 0x15a7311cb6d2d3c9ab)) (.fork (.leaf 0x2b85a7ee9b3) (.leaf 0xa8169c74939244))))))
      (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x2b3cacd) (.leaf 0xa6f53c9))
      (.leaf 0x368dae7eb85)) (.fork (.leaf 0x2b853124c01) (.leaf 0x2d21ae46a01))) (.fork (.fork
      (.leaf 0x2b4d0474113) (.leaf 0xda5368a56994173d98dd6)) (.fork (.leaf 0xa7d5239)
      (.leaf 0xb48d24e317ca7e)))) (.fork (.fork (.fork (.fork (.leaf 0x4f493d0) (.leaf 0xa7d4111))
      (.leaf 0x125a494124648f0e83)) (.fork (.leaf 0x15bb3dece95) (.leaf 0xae82b9ea834111))) (.fork
      (.fork (.leaf 0x2b8f2b04a73) (.leaf 0x9e726d49ab)) (.fork (.leaf 0x2ba7571d563)
      (.leaf 0xb4553db))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x3774dd7)
      (.leaf 0xda32a17a8129fca7e95b1569d427505d3c73dc8f68)) (.leaf 0x3695b4d6d17)) (.fork
      (.leaf 0xf8537d4cdd) (.leaf
      (words [0x7e29f4a6826a4113, 0xcda0317cbf82db4a, 0x6f555849110be379, 0x4ae32a04a7ea9f9a,
      0xd34b4c2d2db4aaba, 0x96ec0bad2eaeb4da, 0x39b5e0])))) (.fork (.fork (.leaf 0xde32b0c9b5)
      (.leaf 0x369456994193d98dd6)) (.fork (.leaf 0x2a03508d3c9) (.leaf 0xc60)))) (.fork (.fork
      (.fork (.leaf 0xae46b8f) (.leaf 0x2d1eb45124f)) (.fork (.leaf 0xa74d0ab)
      (.leaf 0x3691b4c2ce7a835245317ca6b))) (.fork (.fork (.leaf 0xe952dd4b4d)
      (.leaf 0xda6eba6ae12a153e1cf6b)) (.fork (.leaf 0x2ea9a7d69c5) (.leaf
      (words [0x703d98daa3008a6a, 0x9427505d3e74954f, 0xe4ab8eae26b55a86, 0x7b4aaba6ae8ab94a,
      0x681bb2aec5baa2ea, 0xe0af])))))))

/-- A part of `db8_16`. -/
def db8_16_47 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x29dca73) (.leaf 0xaea4c05))
      (.leaf 0x2eafae56b55)) (.fork (.leaf 0x29f93124bf9) (.leaf 0xbb02d30ae82a10))) (.fork (.fork
      (.leaf 0xda5f695) (.leaf 0x2a1aa84155c4f24d8c)) (.fork (.leaf 0x13c748dd1ab)
      (.leaf 0x2d31b48eba0ae213dc48ecc5f3030c02)))) (.fork (.fork (.fork (.fork (.leaf 0x441d101)
      (.leaf 0xae76b843658111)) (.leaf 0xc183038c042fe8b4d)) (.fork (.leaf 0x2eaf3794da7)
      (.leaf 0x3697a81a9faa7d15c556f555c55693c742b0ddd317ca6b))) (.fork (.fork
      (.leaf 0x2a112b3ca6b) (.leaf 0x3a54b772d3c9ab)) (.fork (.leaf 0x2a17571d559)
      (.leaf 0xc512dd49a9))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x33a0ce6)
      (.leaf 0x2ebcbac6d2caeaa9f955d156a3dd4c183038a8829f8111)) (.leaf 0x2ed7b53ece7)) (.fork
      (.leaf 0x2ec931acc19) (.leaf
      (words [0x6a276c9c926fc9a9, 0x8c5f3058b7529d0a, 0x5895584f9d24e36a, 0x6ae92b9aa8515bb5,
      0xea8b4dad34b4cad2, 0x3690bb02])))) (.fork (.fork (.leaf 0xc492ae49ab)
      (.leaf 0x2a0055592392fd8a66)) (.fork (.leaf 0x2ec54a95255) (.leaf 0xb4529bb55e8c5f)))) (.fork
      (.fork (.fork (.leaf 0x2a10a83aa0ca82aa08) (.leaf 0xae5ab8c55992413018a76)) (.fork
      (.leaf 0xbabcf73) (.leaf 0x3697da46a0c4961244317ca66))) (.fork (.fork (.leaf 0x36832b0cab9)
      (.leaf 0xe08381ee07381a)) (.fork (.leaf 0x2ba7a85e9b3) (.leaf 0x2ba4a6c53dc4960c1a))))))
      (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x2fecbf7) (.leaf 0x36903db0ddc))
      (.leaf 0x381dae6eb8f)) (.fork (.leaf 0x2bab31a4c05) (.leaf 0x43f0f6c))) (.fork (.fork
      (.leaf 0xb4ac11b) (.leaf 0xe0e3810d07)) (.fork (.leaf 0xae15247) (.leaf
      (words [0x7d29a09b526a4113, 0x8c5f3034bf82d14a, 0xf6d0be36a8da0365, 0x4b4c2d2da7e55584,
      0x39b5b4dad3]))))) (.fork (.fork (.fork (.fork (.leaf 0x559d561) (.leaf 0x29c7))
      (.leaf 0x2ec0b4c2ba0a840f7d)) (.fork (.leaf 0xae14f69) (.leaf 0x15c456e8c5f2dd8b4427949ab)))
      (.fork (.fork (.leaf 0x2d152ae4a7b) (.leaf 0xbac6a0150853e7)) (.fork (.leaf 0x2eaf56cd575)
      (.leaf 0x2ec93060c142a109ab))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x3dacf67)
      (.leaf 0x3683a7f15a74f1d23b)) (.leaf 0x3825b4d6d21)) (.fork (.leaf 0x93ecd8d)
      (.leaf 0xbb0157a4f9d0ca36a8c5f))) (.fork (.fork (.leaf 0x4944a7f)
      (.leaf 0x2ecab4ead36aeaaba6)) (.fork (.leaf 0x2d1550653db) (.leaf 0xe08768c)))) (.fork (.fork
      (.fork (.leaf 0x2d1cb46ad18b45ad14) (.leaf 0x3820da4129d3180ad0)) (.fork
      (.leaf 0x2b8f441d0b1) (.leaf 0x3691a834c5f))) (.fork (.fork (.leaf 0x4964c19)
      (.leaf 0x2ddc9e526cc9a9)) (.fork (.leaf 0x3683a81e9f5) (.leaf 0xb451570493d0c0))))))

/-- A part of `db8_16`. -/
def db8_16_48 : Bank ℕ :=
  .fork db8_16_46 db8_16_47

/-- A part of `db8_16`. -/
def db8_16_49 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x29b0a6a29a0a66) (.leaf 0x3034b6d))
      (.leaf 0x2d23ae3eb4b)) (.fork (.leaf 0x15a93124b77) (.leaf
      (words [0x5f2fe0b6d29a09dd, 0x141742d0de73658c, 0x822a04a7ea9f9556, 0x4b396ba6ae92a0ca,
      0xd22b47ad1cb46ad1, 0xb2eaabaa2d36b492, 0xda06ec0bad2eaeba, 0xe097821])))) (.fork (.fork
      (.leaf 0xbaf6ebb) (.leaf 0xc6a3180b6d)) (.fork (.leaf 0x2ec144450cb) (.leaf 0x3691b4c4c5f))))
      (.fork (.fork (.fork (.fork (.leaf 0x42fd0bb) (.leaf 0x2b9c2a20111)) (.leaf 0x382bbb2eeb7))
      (.fork (.leaf 0x2d15376cda1) (.leaf 0x2d23b45541a4f6cc492dd4b6d))) (.fork (.fork
      (.leaf 0x29bb29eca67) (.leaf 0x2dd4b43279c9a9)) (.fork (.leaf 0x29f5569d559)
      (.leaf 0x15bb2ddcb4d279c9a9))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x3184c5d) (.leaf
      (words [0x6b3010a8829d011d, 0x125b496124e48e8f, 0x7e55b3569d562556, 0xabb26baaa85aa00a,
      0x2ec]))) (.leaf 0x2eafb486ce7)) (.fork (.leaf 0x2eb13144c15) (.leaf 0xda5eba7ae32b84)))
      (.fork (.fork (.leaf 0xbf929a49ab) (.leaf 0x2ea6b45ab865058f6d)) (.fork (.leaf 0xbaad25b)
      (.leaf 0xb452a164f6cc5f)))) (.fork (.fork (.fork (.leaf 0xa6ca9b0)
      (.leaf 0xa80a9f855612392fe0a68)) (.fork (.leaf 0xb494f77)
      (.leaf 0x3683a7e556049692584910f6d3068c163000a6a))) (.fork (.fork (.leaf 0x2ebf2b3ca8b)
      (.leaf 0xa7f29faa7e29f4)) (.fork (.leaf 0x2b8fa81e9b1) (.leaf 0xbabeb91a6c53db)))))) (.fork
      (.fork (.fork (.fork (.fork (.fork (.leaf 0x2d10b42) (.leaf 0xe09369457112a5))
      (.leaf 0x3697aeaeb85)) (.fork (.leaf 0x2b9f317cc05)
      (.leaf 0x39b7baf2ba6ae72a10a8313c73decc5f2dd4b4329989ab))) (.fork (.fork (.leaf 0xae8c111)
      (.leaf 0x382ae0814213dd8de6)) (.fork (.leaf 0x2a154a95237) (.leaf 0x2d23317ca7e)))) (.fork
      (.fork (.fork (.fork (.leaf 0x509d423) (.leaf 0x29bc)) (.leaf 0xba9ad16ae1a9f65058f6d))
      (.fork (.leaf 0xa7ecf6d) (.leaf 0x2a09))) (.fork (.fork (.leaf 0x2b9f2b3ca77)
      (.leaf 0x31a0c5e)) (.fork (.leaf 0x2d1f56c556d) (.leaf 0xaeaaba6ae193db3dd4c03))))) (.fork
      (.fork (.fork (.fork (.fork (.leaf 0x379cde3) (.leaf 0xda069f5569d2582a20111))
      (.leaf 0x3821b4b6d1f)) (.fork (.leaf 0x509cde5) (.leaf 0xb4c13dd42fcda0317c11d))) (.fork
      (.fork (.leaf 0x48eca6b) (.leaf 0x3dd0f6a)) (.fork (.leaf 0x2b85505d3d3) (.leaf 0x141b))))
      (.fork (.fork (.fork (.leaf 0xae86b9d) (.leaf 0xbadaeac55e92573068a8a)) (.fork
      (.leaf 0x2a0f44450ab) (.leaf 0xda46d30a834c5f))) (.fork (.fork (.leaf 0x48ecbfd)
      (.leaf 0x2d19ae32b8aae12b55505d3d1)) (.fork (.leaf 0x2eafa8169c7) (.leaf 0x13dc4968113))))))

/-- A part of `db8_16`. -/
def db8_16_50 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x2a28a882a18a84) (.leaf 0xaead0b7))
      (.leaf 0x3681ae4eb85)) (.fork (.leaf 0x2a0f317cbfd)
      (.leaf 0xe6df697da0eec4b4daba656c8f75317cac3))) (.fork (.fork (.leaf 0xe6db9b4)
      (.leaf 0x2d36b4b156c4f6cd9c)) (.fork (.leaf 0x55bd24f)
      (.leaf 0x2ec0ae26a01a7d5570557141742f8c5f305811b)))) (.fork (.fork (.fork (.fork
      (.leaf 0x494524b) (.leaf 0xda0eb85505c11d)) (.leaf 0xda63670d923620cdf)) (.fork
      (.leaf 0x10113a04e77) (.leaf 0x2a16317cb6d))) (.fork (.fork (.leaf 0x2b4d29f4a73)
      (.leaf 0x4468c69)) (.fork (.leaf 0x2b8f56c5563)
      (.leaf 0x2ecaa852a04a7e957a55613e74f210be42d0daa3680d962fe8bf829a8a68))))) (.fork (.fork
      (.fork (.fork (.fork (.leaf 0x365cd93) (.leaf 0xaeaab9da83a9b355d156a48f10c842f8d963630a6c))
      (.leaf 0x3683b48ed19)) (.fork (.leaf 0xe77339ccdd) (.leaf
      (words [0xf82db4ab92774113, 0x8f773dacda0317cb, 0x6f55c755b13db42f, 0x4b4c2d21ae3a9f9a,
      0x821da06ec0b4dad3, 0xe097])))) (.fork (.fork (.leaf 0xd07279c9b5)
      (.leaf 0x381a56e929d3168aca)) (.fork (.leaf 0x29bd4f753c9) (.leaf 0xc5f)))) (.fork (.fork
      (.fork (.leaf 0xad32b4a) (.leaf 0xb482d1655a924b3028a7a)) (.fork (.leaf 0x55750ab)
      (.leaf 0xa834acf29d4111))) (.fork (.fork (.leaf 0xd913004b43) (.leaf
      (words [0x22db4a722774111, 0xcdaa3630cdd317cc, 0x5713c742a8e95379, 0xda842a01a6cd5625,
      0xba4ae52b8aae26b4, 0x3821bb02d24b47a]))) (.fork (.leaf 0x2d19a7e69bd) (.leaf 0xbabd258))))))
      (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x301cc03)
      (.leaf 0x2ecabb16ba6496d2582a20111)) (.leaf 0x3825aeaeb8f)) (.fork (.leaf 0x2d153124c11)
      (.leaf 0xbb02ea6b4bad2ab48ab93a6f55bd558124e317cc183010b6d2d3ca88))) (.fork (.fork
      (.leaf 0x2ecd) (.leaf 0x156649190b63658c0629d8111)) (.fork (.leaf 0x2ce7495d24d)
      (.leaf 0xbaf6d2bae92a1455d95625560daa3630d883618c5f2d3c9a9)))) (.fork (.fork (.fork
      (.leaf 0x55c556d) (.leaf 0xde63770cf1)) (.fork (.leaf 0xae54f75)
      (.leaf 0x15b33374b432b3cac127749bc))) (.fork (.fork (.leaf 0x2d2f2b3ca7f)
      (.leaf 0x14213dd4111)) (.fork (.leaf 0x2b4da6f69b3) (.leaf 0x13db3dd4111))))) (.fork (.fork
      (.fork (.fork (.fork (.leaf 0x3dd4f73) (.leaf 0xa7f12582a20111)) (.leaf 0x368dbaf6ea9))
      (.fork (.leaf 0x2a1737dcd89) (.leaf 0x2d24b48ad1e317cb6d))) (.fork (.fork
      (.leaf 0x13d329cc9dd) (.leaf 0xb3953e5)) (.fork (.leaf 0x2d1f50953dd)
      (.leaf 0x3a5cb6d26cc9a9)))) (.fork (.fork (.fork (.leaf 0xb49ed23)
      (.leaf 0x382ada692a731a8ada)) (.fork (.leaf 0x2bab446d0b7) (.leaf 0xda46d30317c11d))) (.fork
      (.fork (.leaf 0x13c92fe4b6d) (.leaf 0xda06b96ae1cf77)) (.fork (.leaf 0x3695a86e9f5)
      (.leaf 0xb49ad22b482d1e))))))

/-- A part of `db8_16`. -/
def db8_16_51 : Bank ℕ :=
  .fork db8_16_49 db8_16_50

/-- A part of `db8_16`. -/
def db8_16_52 : Bank ℕ :=
  .fork db8_16_48 db8_16_51

/-- A part of `db8_16`. -/
def db8_16_53 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x27209c6) (.leaf 0xb4eca7f))
      (.leaf 0x2d15ae26b4b)) (.fork (.leaf 0x156b302cb75) (.leaf 0x3681ae10c5f2ddcb6d))) (.fork
      (.fork (.leaf 0xbab6ea7) (.leaf 0xc6a3180b6b)) (.fork (.leaf 0x2eaf441d0c5)
      (.leaf 0x368356ccac3)))) (.fork (.fork (.fork (.fork (.leaf 0x42d50b1)
      (.leaf 0xae7525929d4111)) (.leaf 0x381bbaeeeb1)) (.fork (.leaf 0x2bb7383cd93) (.leaf
      (words [0x7029b0a6826ac113, 0xc0e302cc043000a, 0x2f8ddd366cc6b306, 0x84f6d24048f10c84,
      0x9b355b1560557155, 0xb2a18a852a06a6f6, 0xb4])))) (.fork (.fork (.leaf 0x15a92ae49e7)
      (.leaf 0x3a04c643168b6d2d5cad62b309e6276c9c9)) (.fork (.leaf 0xbb0d3e7)
      (.leaf 0xda06ecab456ce5aeaeb9ba80d427))))) (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x3148c50) (.leaf
      (words [0x8829d09e426a411d, 0xcc1a3010b4f2d14a, 0x96d258493923a3da, 0xa7e55c555895584,
      0xecab45abaaa85aa0, 0x381bda06]))) (.leaf 0x2eafb49ece5)) (.fork (.leaf 0x2d3b31a4c0f)
      (.leaf 0x39b7ba9ad22ae82b98a85956c4938f6d3030acf2a20a6a26f411d))) (.fork (.fork
      (.leaf 0xb6d27749ab) (.leaf 0x4a811103180ad0)) (.fork (.leaf 0x2d394aad24f)
      (.leaf 0x368da8329f5)))) (.fork (.fork (.fork (.leaf 0x56f15ba)
      (.leaf 0xa80a9f855612372fe0a68)) (.fork (.leaf 0xb47cf71)
      (.leaf 0x3697da46ebbb47eba0317cc02))) (.fork (.fork (.leaf 0x2eb12b04a85)
      (.leaf 0x56c95a83da0e96317cb6d2b0c9b5)) (.fork (.leaf 0x2b8ba7d69b3)
      (.leaf 0x2d2cb4aad26b4715704938a7f)))))) (.fork (.fork (.fork (.fork (.fork (.fork
      (.leaf 0x2b6cad5) (.leaf 0xb47d427)) (.leaf 0x3691ae86b8d)) (.fork (.leaf 0x2b913144c01)
      (.leaf 0xa83cacf29a0a66))) (.fork (.fork (.leaf 0xae3c111) (.leaf 0x369ada414193db0ddc))
      (.fork (.leaf 0xa7ed23d) (.leaf 0xb6b2d3c9dd26cc9ab)))) (.fork (.fork (.fork (.fork
      (.leaf 0x507141a5061416) (.leaf 0x11d)) (.leaf 0x157455a95605558e97)) (.fork
      (.leaf 0xa7d4f67) (.leaf 0x496124e491123a))) (.fork (.fork (.leaf 0x2b8f2b0ca77)
      (.leaf 0x9c926d49ab)) (.fork (.leaf 0x2d15569d56f) (.leaf 0xda04f75))))) (.fork (.fork (.fork
      (.fork (.fork (.leaf 0x3798de43788de0) (.leaf 0x55e125a4960f6b3060a88))
      (.leaf 0x381db4aed1f)) (.fork (.leaf 0x10bd3674ce9) (.leaf 0xb49ad24b48ad1e317cb6d))) (.fork
      (.fork (.leaf 0xe97279c9bf) (.leaf 0xe089425)) (.fork (.leaf 0x2b4d4f753d3) (.leaf 0xacf))))
      (.fork (.fork (.fork (.leaf 0x2ba0ae7ab9cae6ab98) (.leaf 0xbad2eaa55e12553060a88)) (.fork
      (.leaf 0x29f543f50a7) (.leaf 0x3683babed26ae5ab94ae32b84a6f411d))) (.fork (.fork
      (.leaf 0xf73314cb4f) (.leaf 0xe097821da06eb1b4d2a14a6c4f873dacde73008a72)) (.fork
      (.leaf 0x2eada7d69c7) (.leaf 0x13dc4954113))))))

/-- A part of `db8_16`. -/
def db8_16_54 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x2a04a7b) (.leaf 0xb4e4c11))
      (.leaf 0x2eb1ae3eb57)) (.fork (.leaf 0x2a03314cbf9)
      (.leaf 0x3683b4c6d1eae9aa1056c8f75317cac3))) (.fork (.fork (.leaf 0xe07781b)
      (.leaf 0x2ba4ae695604f4cd90)) (.fork (.leaf 0x13e7495d1ad) (.leaf 0xb48ed194f74c5f)))) (.fork
      (.fork (.fork (.fork (.leaf 0x48f123a48e1236) (.leaf 0xae74111)) (.leaf 0xda43668d903618cdd))
      (.fork (.leaf 0x2ec537d4da5) (.leaf
      (words [0x7529c09e726ac11d, 0x55bd4f752463774b, 0x81aa04a7ea9f4571, 0xae7ab84a85aa0ea,
      0x697da47683bac6ba, 0x3])))) (.fork (.fork (.leaf 0x2a192b6ca6b) (.leaf 0xb592d3c9ab)) (.fork
      (.leaf 0x2b87569d561) (.leaf 0xaeaaba6ae1d5a6505d3d33d989e7))))) (.fork (.fork (.fork (.fork
      (.fork (.leaf 0x3634d87) (.leaf 0x2a1a55e957055713c743210be3630bfb)) (.leaf 0x3681b49ed15))
      (.fork (.leaf 0x36813144c47) (.leaf 0xda06d22b4669fca7e94223ddc11b))) (.fork (.fork
      (.leaf 0xcdf26fc9b5) (.leaf 0x2ea855d92573058a86)) (.fork (.leaf 0xe08d2ab)
      (.leaf 0x2d18b4513dd3680c5f)))) (.fork (.fork (.fork (.leaf 0xa85ea15)
      (.leaf 0xae5ab8c55992433018a76)) (.fork (.leaf 0xbadcf75) (.leaf 0xe6d55c556f4cdf27949b5)))
      (.fork (.fork (.leaf 0xce92d64b45) (.leaf 0x368da6cd5b3569d29b3a54de73374c5f2db4ac32774113))
      (.fork (.leaf 0x2d15a7d69bb) (.leaf
      (words [0x174f6cd962fe8a6a, 0xaa1aa6c55bd569d4, 0x48ebaaae96b8cae2, 0x1bb2eeb4babad36b,
      0x382be06f68]))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x3018c043008c00)
      (.leaf 0xb3953c9)) (.leaf 0x381bae6eb91)) (.fork (.leaf 0x2ce53054c0b) (.leaf
      (words [0x42dd4b4f29989ab, 0x53c73decc5f3060c, 0x4aad16b452a10a6f, 0x1bb02ebcba9ad2eb,
      0x39b7da5f69])))) (.fork (.fork (.leaf 0x2ea5) (.leaf 0x2ed6bb31579)) (.fork
      (.leaf 0xae3d247) (.leaf 0x2ea9b465419)))) (.fork (.fork (.fork (.leaf 0x55b556b)
      (.leaf 0x2ec4b4d2ba4a850f87)) (.fork (.leaf 0xae34f6b) (.leaf 0x2d3c9c726f49a9))) (.fork
      (.fork (.leaf 0x2d212b04a7b) (.leaf 0x2ddcac127949a9)) (.fork (.leaf 0x368156c55a7)
      (.leaf 0x2d18b45abaaae193db3dd4c04))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x3db4f6b)
      (.leaf 0xda57681aeaab89ae12a1a306411d)) (.leaf 0x3681bac6ea7)) (.fork (.leaf 0x29f5376cd87)
      (.leaf
      (words [0xe73680c0c2b3ca7f, 0xd57a55b13dd4938d, 0xe9aba4ae469f9a6c, 0x6b4c2d28b48ace5a,
      0x68dbb02eb4babad3, 0x39b5e097])))) (.fork (.fork (.leaf 0x4a84acf) (.leaf 0x2ce54f953dd))
      (.fork (.leaf 0x2d1950653dd) (.leaf 0xbaead22b456ce555ed427505cc04)))) (.fork (.fork (.fork
      (.leaf 0xb476d19) (.leaf 0xe09b69657192a53198ad6)) (.fork (.leaf 0x2b9f44450b5)
      (.leaf 0x3691b4c2a10317c11d))) (.fork (.fork (.leaf 0x4a84c5f) (.leaf
      (words [0xe73658d8c2db49dd, 0x2a16a8514173e14d, 0x47ad1cb46ad18b45, 0x1da06eb4babad24b,
      0xe09782]))) (.fork (.leaf 0x3691a8369f5) (.leaf 0x4a992a4))))))

/-- A part of `db8_16`. -/
def db8_16_55 : Bank ℕ :=
  .fork db8_16_53 db8_16_54

/-- A part of `db8_16`. -/
def db8_16_56 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x29d8a7429c8a70) (.leaf 0xa86cbfb))
      (.leaf 0x2ea7ae1eb55)) (.fork (.leaf 0x29bd3034bf9)
      (.leaf 0xda0eb98ae4eb8d569d4234f44f723788c5f2b0ca72))) (.fork (.fork (.leaf 0xbb2eec5)
      (.leaf 0x57195bc3a58d06)) (.fork (.leaf 0x369b446d0fd) (.leaf 0xda44c5f)))) (.fork (.fork
      (.fork (.fork (.leaf 0x43250c5) (.leaf 0x3683a7f14174f1d23b)) (.leaf 0xa8829f8a7429a89bd))
      (.fork (.leaf 0x2d2b37acd9b) (.leaf 0xb47941c317cb6d))) (.fork (.fork (.leaf 0x2a012b04a67)
      (.leaf 0x15c73a5cd07)) (.fork (.leaf 0x2a0156c5557) (.leaf 0x3683509cf722ddc9e7))))) (.fork
      (.fork (.fork (.fork (.fork (.leaf 0x31a4c67) (.leaf 0xbb2eeb4bababa7a7d4c182a20111))
      (.leaf 0x2ebdb4b6ce7)) (.fork (.leaf 0x2ebf317cc1b) (.leaf 0x5075106))) (.fork (.fork
      (.leaf 0xc0d29f49ab) (.leaf 0xbaead2aae68f7d)) (.fork (.leaf 0xbabd25b) (.leaf
      (words [0x22fe8a7429c8111, 0x8da03630c5f3010c, 0xf9d3dd4f490be42a, 0x8ae92a1455895584,
      0xec4bb0aec0b48ad1, 0x2]))))) (.fork (.fork (.fork (.leaf 0xa7f69f9)
      (.leaf 0xa8029f6555923d2fd8a66)) (.fork (.leaf 0xbaacf6b) (.leaf 0x3691da04c5f))) (.fork
      (.fork (.leaf 0x2ecb2b64a89) (.leaf 0xbab2eaabaa2ea6)) (.fork (.leaf 0x2b9da8369b3)
      (.leaf 0x2b88ae11245)))))) (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x2db0b6a)
      (.leaf 0xb4d2d2a55a8d9a)) (.leaf 0x369bae8eb87)) (.fork (.leaf 0x2ba13184c07)
      (.leaf 0x2d26b48957455b156055592504938c183010bfa2dd4b4d2a00a7c))) (.fork (.fork
      (.leaf 0xb45c11b) (.leaf 0x3822e061425)) (.fork (.leaf 0x2b57495d243)
      (.leaf 0x29f4317cb4f29f8113)))) (.fork (.fork (.fork (.fork (.leaf 0x5575557) (.leaf 0x2b4a))
      (.leaf 0x2ebcb4b2b9ca830f7b)) (.fork (.leaf 0xa81cf75) (.leaf 0x368156c4ac1))) (.fork (.fork
      (.leaf 0x2bab2b64a75) (.leaf 0x56a54265090d052dd4b6d2d149ab)) (.fork (.leaf 0x2d35571556b)
      (.leaf 0xa7f155c48f0f752ff0a6c))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x39e0e76)
      (.leaf 0x29fc569d25848f4c182a20111)) (.leaf 0x3821b4c6d27)) (.fork (.leaf 0x15bd37b4d07)
      (.leaf 0xb49ed22b462b84317cb6d))) (.fork (.fork (.leaf 0x4914a77)
      (.leaf 0xe0ab82050994243dd8de6)) (.fork (.leaf 0x2b93508d3d3) (.leaf 0xad0)))) (.fork (.fork
      (.fork (.leaf 0xaea6ba5) (.leaf 0xe07368c56f129b3170acc)) (.fork (.leaf 0x2a1b446d0ad)
      (.leaf 0xda5f691b486ba0a834c5f))) (.fork (.fork (.leaf 0x491cc05)
      (.leaf 0xbb2aec0b466ce7a6f53c74960daa2db49dd)) (.fork (.leaf 0x3681a8169f5)
      (.leaf 0x2d33))))))

/-- A part of `db8_16`. -/
def db8_16_57 : Bank ℕ :=
  .fork (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x2ae0ab6) (.leaf 0xe0ad107))
      (.leaf 0x3683ae4eb89)) (.fork (.leaf 0x2a1931a4bfd) (.leaf 0xb486b91a8069b3))) (.fork (.fork
      (.leaf 0x29ff) (.leaf 0x2d3ab4c15704f74da0)) (.fork (.leaf 0x29b3490d239)
      (.leaf 0x2d37ae4aa143674d8c3618c5f)))) (.fork (.fork (.fork (.fork (.leaf 0x496d259)
      (.leaf 0xda52b843668111)) (.leaf 0x10c842f90b442a8e79)) (.fork (.leaf 0x506cf6b)
      (.leaf 0x3060c0e3010bfa))) (.fork (.fork (.leaf 0x2b852ae4a75)
      (.leaf 0x33a4c5f2dd8b6b2d649ab)) (.fork (.leaf 0x2b9d56f5563)
      (.leaf 0x2d15a6cd427505d3d32dd49a9))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x369cda5)
      (.leaf
      (words [0x143038a8429ac111, 0x8ddd3680d8c3060c, 0x5d156a495123a42f, 0xcae9ab96ae52b845,
      0x68dda0eebcbac6d2, 0x3825da6f]))) (.leaf 0x3691b4c6d1d)) (.fork (.leaf 0xe953414cdd) (.leaf
      (words [0xfa2fe0a6a29a0113, 0x8da03658d88317cb, 0xf4d3c843210be36a, 0xa852a04a7e95584,
      0x2ba])))) (.fork (.fork (.leaf 0xd9b29ec9b3) (.leaf 0x369657192ab3198ad6)) (.fork
      (.leaf 0x29f550753c7) (.leaf 0xc6b)))) (.fork (.fork (.fork (.leaf 0xae36b87)
      (.leaf 0xb482d1655a924d3028a7a)) (.fork (.leaf 0x55c50bf)
      (.leaf 0xda5f691b47ed19a834c5f3038a7e))) (.fork (.fork (.leaf 0xda7305cb45)
      (.leaf 0x10cb42f90bc42d10b24070e77)) (.fork (.leaf 0x2d29a8469bd)
      (.leaf 0x4f7125a495c113)))))) (.fork (.fork (.fork (.fork (.fork (.fork (.leaf 0x3044c0b)
      (.leaf 0xae42b8655812443000a70)) (.leaf 0x382baeaeb97)) (.fork (.leaf 0x2d29317cc0d)
      (.leaf 0x2ec0baf2ea6b48ad21b452b8e56f524e317cc183010b6d2d3ca88))) (.fork (.fork
      (.leaf 0x3827) (.leaf 0x157049410c03680c102a0011b)) (.fork (.leaf 0xb455251)
      (.leaf 0x2d35ae9aba4a8313dd43210b436a8d96317cbf829f8a68)))) (.fork (.fork (.fork
      (.leaf 0x55ed575) (.leaf 0xf763db0e81)) (.fork (.leaf 0xae64f7d)
      (.leaf 0xda5f691da0eeb1b4daba0ae3ab86a8329b34f1d2464910c5f30009db))) (.fork (.fork
      (.leaf 0x2d312b44a81) (.leaf 0xc51311c9a9)) (.fork (.leaf 0x2b89a7d69b1)
      (.leaf 0xb4613db))))) (.fork (.fork (.fork (.fork (.fork (.leaf 0x3e18f84)
      (.leaf 0x4960a8829ac111)) (.leaf 0x381bbaf6eaf)) (.fork (.leaf 0x2b85376cd97)
      (.leaf 0xbaa157b4f4d25842f90aa3658c5f3058a7e29a8113))) (.fork (.fork (.leaf 0x14172adc9db)
      (.leaf 0xda4111b3db0ddc)) (.fork (.leaf 0xb4cd3db) (.leaf 0xb752d0c9a9)))) (.fork (.fork
      (.fork (.leaf 0xb4c6d2d) (.leaf 0x2b58acc27989db26f89b4)) (.fork (.leaf 0x2d1f441d0bb)
      (.leaf 0xda46d36b4d2a0355c156c317ca7f))) (.fork (.fork (.leaf 0x13dd3034b6d)
      (.leaf 0xb4569f5)) (.fork (.leaf 0x3697a85e9f9) (.leaf 0xa83ca6b))))))

/-- A part of `db8_16`. -/
def db8_16_58 : Bank ℕ :=
  .fork db8_16_56 db8_16_57

/-- A part of `db8_16`. -/
def db8_16_59 : Bank ℕ :=
  .fork db8_16_55 db8_16_58

/-- A part of `db8_16`. -/
def db8_16_60 : Bank ℕ :=
  .fork db8_16_52 db8_16_59

/-- A part of `db8_16`. -/
def db8_16_61 : Bank ℕ :=
  .fork db8_16_45 db8_16_60

/-- A part of `db8_16`. -/
def db8_16_62 : Bank ℕ :=
  .fork db8_16_30 db8_16_61

/-- The clauses of the refutation of the board 8_16. -/
def db8_16 : Bank ℕ :=
  db8_16_62

end RACatalog.S4N0.RA2997
