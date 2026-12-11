/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S4N0.RA1891.Base
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part335
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part634
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1001
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1121
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1225
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1423
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1554
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1891
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1936
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2108
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2389
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2390
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2458
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2498
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2515
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2529
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2537
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2540
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2556
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2564
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2575
public import Solution.Theory.Chunks9

/-!
# The refutation of $1891_{3013}$, part 2576
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S4N0.RA1891

open Cslib.RelationAlgebra

/-- The lemmas of part 2576. -/
def lemmas2576 : List CycleCode.ChunkLemma :=
  [⟨8, 0o121113210134433210234341320341414330344144430133331410123444310, 0, 1, 3, 4,
    [0x00200536810, 0x11300068510, 0x21136105782, 0x10100010483, 0x30200510863, 0x40036054128,
    0x10400083621], [0, 1, 2, 0, 1, 2, 3, 4, 4, 0, 3, 4, 4, 4, 5, 6, 6]⟩,
   ⟨8, 0o224133420113134210443314140343313430344313430413333440144134110, 0, 1, 3, 4,
    [0x11300048610, 0x10200037810, 0x11100001584, 0x10100050683, 0x50200037810, 0x51100064583,
    0x51300048610, 0x31200701834, 0x60200410863, 0x11400084320], [0, 1, 2, 3, 4, 5, 6, 6, 2, 6, 6,
    7, 7, 0, 2, 4, 4, 5, 6, 2, 7, 8, 8, 7, 9, 9]⟩,
   ⟨8, 0o421423140113244210341341130444443440233221420123434310114443210, 0, 1, 3, 4,
    [0x11100001783, 0x70276354810, 0x10200065810, 0x80658376410, 0x91237456801, 0xa1783657401,
    0xb1100534081, 0x61100410583, 0x30500801534], [0, 1, 2, 2, 3, 4, 5, 0, 6, 0, 1, 7, 5, 0, 0, 8,
    0, 2, 3]⟩,
   ⟨8, 0o222212420431342240434342340313121330144134110332433430142414310, 0, 1, 3, 4,
    [0xc1300158023, 0xd1315468023, 0x31300038415, 0xe1114037285, 0xf0461083527, 0x31300058143],
    [0, 1, 0, 2, 3, 4, 5, 5]⟩,
   ⟨8, 0o314123330241342120222244420343411230344232430313423430132444110, 0, 1, 3, 4,
    [0xc1300148073, 0x100373418502, 0x110263012875, 0xf0461083475, 0x31300038214, 0x31300048123],
    [0, 1, 2, 3, 0, 4, 5, 5]⟩,
   ⟨8, 0o111443410344243130343311430142444410133423410423432340143143210, 0, 1, 4, 4,
    [0x31100610783, 0x120785071623, 0xc1000034568, 0x31100405386, 0x61500810763, 0x131271056832],
    [0, 1, 0, 2, 3, 0, 0, 4, 5, 4, 4, 4]⟩,
   ⟨5, 0o413300040134000110430003340100034310, 0, 1, 4, 4, [0xb0400354120, 0xb1300345021,
    0x140300325410, 0x01300345201, 0x00400254301, 0xc0100032154, 0x60000401325, 0x30000201345],
    [0, 1, 2, 3, 4, 5, 6, 7]⟩]

/-- The networks of the lemmas of part 2576 are well formed and occur in no representation. -/
theorem dead2576 : ∀ p ∈ lemmas2576.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunkW _
    (auts := auts)
    (prev :=
      [lemmas335.map (fun l => (l.n, l.code)),
       lemmas634.map (fun l => (l.n, l.code)),
       lemmas1001.map (fun l => (l.n, l.code)),
       lemmas1121.map (fun l => (l.n, l.code)),
       lemmas1225.map (fun l => (l.n, l.code)),
       lemmas1423.map (fun l => (l.n, l.code)),
       lemmas1554.map (fun l => (l.n, l.code)),
       lemmas1891.map (fun l => (l.n, l.code)),
       lemmas1936.map (fun l => (l.n, l.code)),
       lemmas2108.map (fun l => (l.n, l.code)),
       lemmas2389.map (fun l => (l.n, l.code)),
       lemmas2390.map (fun l => (l.n, l.code)),
       lemmas2458.map (fun l => (l.n, l.code)),
       lemmas2498.map (fun l => (l.n, l.code)),
       lemmas2515.map (fun l => (l.n, l.code)),
       lemmas2529.map (fun l => (l.n, l.code)),
       lemmas2537.map (fun l => (l.n, l.code)),
       lemmas2540.map (fun l => (l.n, l.code)),
       lemmas2556.map (fun l => (l.n, l.code)),
       lemmas2564.map (fun l => (l.n, l.code)),
       lemmas2575.map (fun l => (l.n, l.code))])
    (refs :=
      [(16, 0), (7, 5), (6, 30), (20, 0), (10, 15), (13, 0), (18, 0), (4, 18), (1, 16), (0, 16),
       (11, 23), (14, 0), (17, 0), (8, 17), (5, 25), (3, 13), (9, 5), (2, 11), (12, 28), (19, 9),
       (15, 0)])
    (imports :=
      [(6, 0o311340030414400140433001140430034340100443310),
       (5, 0o114400010434000140430004340100044310),
       (8, 0o333411430441133340144313410324441430243114220411334440143143110),
       (6, 0o341130030143400410334001430430013340400344340),
       (8, 0o443343340313344430441333140234433420144431310143434410234344420),
       (5, 0o114400010334000130430004340100044310),
       (6, 0o334130030143400310344004430130013410300344330),
       (8, 0o442143140311344430441332140343411430144431410433433440114344310),
       (8, 0o442133440113343410434332140413113340144334110443433440143314410),
       (8, 0o333414430123314310414333240133443110433134340434133340144343310),
       (8, 0o344414330433344440131334310243443320114131410334433130134344310),
       (6, 0o343140030341400430313003430410011140300443130),
       (6, 0o431430040133400310431001340430043340100341310),
       (8, 0o443314340334334430411143340424134140431131240434314340134411310),
       (8, 0o413243440142113110334433430214422320112414110333144130143342310),
       (8, 0o423143240144332210344343430314114430312434130423334140122412210),
       (8, 0o143413210341243430332443430421341340131122210423441340123431210),
       (8, 0o124313210443312240113344410343233130122133410413133240122422110),
       (8, 0o143431310113334410413233140314443130443333140241324420134343410),
       (8, 0o431143340143343310143421410413413440432433140313443330133242110),
       (6, 0o114340010314300130144004110330034430100434310)])
    (CycleCode.dead_cons dead335 <|
      CycleCode.dead_cons dead634 <|
      CycleCode.dead_cons dead1001 <|
      CycleCode.dead_cons dead1121 <|
      CycleCode.dead_cons dead1225 <|
      CycleCode.dead_cons dead1423 <|
      CycleCode.dead_cons dead1554 <|
      CycleCode.dead_cons dead1891 <|
      CycleCode.dead_cons dead1936 <|
      CycleCode.dead_cons dead2108 <|
      CycleCode.dead_cons dead2389 <|
      CycleCode.dead_cons dead2390 <|
      CycleCode.dead_cons dead2458 <|
      CycleCode.dead_cons dead2498 <|
      CycleCode.dead_cons dead2515 <|
      CycleCode.dead_cons dead2529 <|
      CycleCode.dead_cons dead2537 <|
      CycleCode.dead_cons dead2540 <|
      CycleCode.dead_cons dead2556 <|
      CycleCode.dead_cons dead2564 <|
      CycleCode.dead_cons dead2575 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S4N0.RA1891
