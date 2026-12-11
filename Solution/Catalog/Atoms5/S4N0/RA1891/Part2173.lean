/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S4N0.RA1891.Base
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part498
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part596
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1457
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1484
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1703
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1864
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1909
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1915
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1972
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1975
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1992
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1993
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1999
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2091
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2128
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2172
public import Solution.Theory.Chunks9

/-!
# The refutation of $1891_{3013}$, part 2173
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S4N0.RA1891

open Cslib.RelationAlgebra

/-- The lemmas of part 2173. -/
def lemmas2173 : List CycleCode.ChunkLemma :=
  [⟨8, 0o143342410314144430411433140133434110333411330212443320144343110, 0, 1, 2, 4,
    [0x01638156704, 0x10608475612, 0x21785376140, 0x30781035764], [0, 1, 2, 3, 0, 2]⟩,
   ⟨8, 0o113134410312432130433433140313412330114343110444343140142344410, 0, 1, 2, 4,
    [0x41658764201, 0x51262745801, 0x60784672501, 0x71668254710, 0x81224567801], [0, 1, 2, 1, 3,
    2, 1, 3, 2, 4]⟩,
   ⟨8, 0o343133430141423410131433410324411330144341210413244440143344110, 0, 1, 4, 2,
    [0x41678365410, 0x71668475301, 0x81245763810, 0x51264357810, 0x60785634710], [0, 1, 2, 3, 4]⟩,
   ⟨8, 0o413132340331344130134443310423411340443334240312443430134443110, 0, 1, 4, 2,
    [0x91462081357, 0xa0226103857, 0xb0782706513, 0xc1560872534, 0xd0658327610, 0xe1213026875,
    0xf1310278536, 0x41648573610, 0x101323018657], [0, 1, 0, 2, 3, 4, 5, 6, 7, 8]⟩,
   ⟨8, 0o134433410441133340114434410313341130442314140143343410143332410, 0, 1, 2, 3,
    [0x50234657801, 0x110668174520, 0x40678635401, 0x70638475610, 0x120562847501, 0x130320178645],
    [0, 1, 2, 3, 0, 4, 5]⟩]

/-- The networks of the lemmas of part 2173 are well formed and occur in no representation. -/
theorem dead2173 : ∀ p ∈ lemmas2173.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunkW _
    (auts := auts)
    (prev :=
      [lemmas498.map (fun l => (l.n, l.code)),
       lemmas596.map (fun l => (l.n, l.code)),
       lemmas1457.map (fun l => (l.n, l.code)),
       lemmas1484.map (fun l => (l.n, l.code)),
       lemmas1703.map (fun l => (l.n, l.code)),
       lemmas1864.map (fun l => (l.n, l.code)),
       lemmas1909.map (fun l => (l.n, l.code)),
       lemmas1915.map (fun l => (l.n, l.code)),
       lemmas1972.map (fun l => (l.n, l.code)),
       lemmas1975.map (fun l => (l.n, l.code)),
       lemmas1992.map (fun l => (l.n, l.code)),
       lemmas1993.map (fun l => (l.n, l.code)),
       lemmas1999.map (fun l => (l.n, l.code)),
       lemmas2091.map (fun l => (l.n, l.code)),
       lemmas2128.map (fun l => (l.n, l.code)),
       lemmas2172.map (fun l => (l.n, l.code))])
    (refs :=
      [(6, 7), (0, 13), (11, 23), (15, 1), (15, 2), (5, 8), (8, 12), (5, 7), (9, 9), (7, 31),
       (7, 30), (1, 18), (2, 31), (3, 26), (13, 7), (11, 26), (10, 22), (4, 26), (12, 7), (14, 2)])
    (imports :=
      [(8, 0o141344110322123430332141230434332340131412310344214330313431430),
       (8, 0o244341120442241440341334430412432440341421130411432440211341120),
       (8, 0o411233240134334110434141340124324310313334230413314140324433130),
       (8, 0o421342440134243210334441330134134310434424340132444310143414310),
       (8, 0o414344340133123110144334310132433410134414310334232330133344310),
       (8, 0o311432430414233140412331140313444130143322110232333420143343310),
       (8, 0o142232410131443410143232310314421430344343130342424430143344410),
       (8, 0o334114230241132320414334440313411130443114140334333430122343310),
       (8, 0o143423310314334430414433140132444110133234310233342320134343310),
       (8, 0o432314340114334310314342130212334120332134130414332340134432110),
       (8, 0o331414330441234340142421410344341430131122410144344310134231410),
       (8, 0o134112410313434330341214130441313440341141430432321440444131340),
       (8, 0o313441430341343130311343430411441140332431130411431340343442130),
       (8, 0o134134410414224340411434140333114130423321340444243240144313410),
       (8, 0o314322330431314140133434310424331340134233210412144340134334110),
       (8, 0o142233310143343410443342440311323430112333110443431140133432410),
       (8, 0o314443430433141140133344310233243320213413320433433140141423310),
       (8, 0o231441320342112330334111430433442340113414310431113140432143340),
       (8, 0o124143310413441240241234120413313440343441130343423430131333410),
       (8, 0o413411440142333110333343430414342340123133110441334240143433410)])
    (CycleCode.dead_cons dead498 <|
      CycleCode.dead_cons dead596 <|
      CycleCode.dead_cons dead1457 <|
      CycleCode.dead_cons dead1484 <|
      CycleCode.dead_cons dead1703 <|
      CycleCode.dead_cons dead1864 <|
      CycleCode.dead_cons dead1909 <|
      CycleCode.dead_cons dead1915 <|
      CycleCode.dead_cons dead1972 <|
      CycleCode.dead_cons dead1975 <|
      CycleCode.dead_cons dead1992 <|
      CycleCode.dead_cons dead1993 <|
      CycleCode.dead_cons dead1999 <|
      CycleCode.dead_cons dead2091 <|
      CycleCode.dead_cons dead2128 <|
      CycleCode.dead_cons dead2172 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S4N0.RA1891
