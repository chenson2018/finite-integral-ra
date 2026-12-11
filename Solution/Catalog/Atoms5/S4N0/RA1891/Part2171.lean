/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S4N0.RA1891.Base
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part379
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part610
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1110
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1114
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1351
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1509
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1626
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1891
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2113
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2123
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2129
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2135
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2166
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2167
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2170
public import Solution.Theory.Chunks9

/-!
# The refutation of $1891_{3013}$, part 2171
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S4N0.RA1891

open Cslib.RelationAlgebra

/-- The lemmas of part 2171. -/
def lemmas2171 : List CycleCode.ChunkLemma :=
  [⟨8, 0o134414110111223310434314140313441330314124130434233140113144310, 0, 1, 4, 4,
    [0x01275042831, 0x10554872031], [0, 1]⟩,
   ⟨8, 0o331413430211344320443441140343141430313133430443443140144413410, 0, 1, 2, 4,
    [0x20126103487, 0x31034106728, 0x40678410326, 0x51146370182, 0x60628753410, 0x70362318705],
    [0, 1, 2, 2, 3, 4, 5]⟩,
   ⟨8, 0o423334140431414240131433310441331340134341410434141340114334310, 0, 1, 4, 4,
    [0x30618074325, 0x80100016085, 0x90054201738, 0xa1785471032, 0xb0140162387, 0xc0648705132],
    [0, 1, 2, 3, 4, 5, 1]⟩,
   ⟨7, 0o343114030144330410343203430143014410310133430104323110, 0, 1, 4, 2, [0xd1617602345,
    0xe0403275416, 0xf1363027154, 0x101214536702, 0x110365247301], [0, 1, 2, 3, 4]⟩,
   ⟨8, 0o331344430141314310141331410343331430444431440134133410244334320, 0, 1, 3, 2,
    [0x120452783416, 0x130374038261], [0, 1, 1]⟩]

/-- The networks of the lemmas of part 2171 are well formed and occur in no representation. -/
theorem dead2171 : ∀ p ∈ lemmas2171.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunkW _
    (auts := auts)
    (prev :=
      [lemmas379.map (fun l => (l.n, l.code)),
       lemmas610.map (fun l => (l.n, l.code)),
       lemmas1110.map (fun l => (l.n, l.code)),
       lemmas1114.map (fun l => (l.n, l.code)),
       lemmas1351.map (fun l => (l.n, l.code)),
       lemmas1509.map (fun l => (l.n, l.code)),
       lemmas1626.map (fun l => (l.n, l.code)),
       lemmas1891.map (fun l => (l.n, l.code)),
       lemmas2113.map (fun l => (l.n, l.code)),
       lemmas2123.map (fun l => (l.n, l.code)),
       lemmas2129.map (fun l => (l.n, l.code)),
       lemmas2135.map (fun l => (l.n, l.code)),
       lemmas2166.map (fun l => (l.n, l.code)),
       lemmas2167.map (fun l => (l.n, l.code)),
       lemmas2170.map (fun l => (l.n, l.code))])
    (refs :=
      [(14, 0), (11, 6), (2, 31), (14, 2), (3, 19), (8, 21), (5, 25), (6, 3), (7, 5), (1, 7),
       (0, 8), (9, 23), (4, 19), (13, 15), (8, 4), (13, 14), (14, 4), (12, 7), (10, 6), (14, 1)])
    (imports :=
      [(8, 0o413143340133144110343313330144413410143413410133434410134143310),
       (8, 0o443413340341433430314143430114441110334144130413314340133444110),
       (8, 0o344341130441113440113434410312431130324413130311142230413344140),
       (8, 0o414134440411133140134334110333211330441314340134333410143321310),
       (8, 0o113441310442122140313413430114442110344413130311244430332144130),
       (8, 0o141143310143314410341441430341113430123431410333141230234413320),
       (8, 0o213344420413442140341343130444433440313441430314434130142443110),
       (8, 0o314234230342143130134344410431422340121314310434431240423441340),
       (5, 0o114400010434000140430004340100044310),
       (8, 0o113423310431344140343133330114441410434233140313414330134344110),
       (8, 0o141334410123441410414331240314433130143344110344434430141343410),
       (8, 0o313443330143441110143443410411443440133443110333441330231443320),
       (8, 0o433114440141433310124333410314311230431144140344334330143331410),
       (8, 0o211434420132121110314341330142442110133314410434232340141443310),
       (8, 0o314321430114343110244314120122234410133234210341432330143123410),
       (8, 0o431114340411334340131421110443311340241131420444343440134231410),
       (8, 0o443121440143123410344433430414113440231214120341244330143311410),
       (8, 0o314134130413433140431134140132313310442341340344312430113332410),
       (8, 0o132413110414413340131432110122444310341141230343142430113341410),
       (8, 0o143143410332443430433423340141412310442443440313441430143242110)])
    (CycleCode.dead_cons dead379 <|
      CycleCode.dead_cons dead610 <|
      CycleCode.dead_cons dead1110 <|
      CycleCode.dead_cons dead1114 <|
      CycleCode.dead_cons dead1351 <|
      CycleCode.dead_cons dead1509 <|
      CycleCode.dead_cons dead1626 <|
      CycleCode.dead_cons dead1891 <|
      CycleCode.dead_cons dead2113 <|
      CycleCode.dead_cons dead2123 <|
      CycleCode.dead_cons dead2129 <|
      CycleCode.dead_cons dead2135 <|
      CycleCode.dead_cons dead2166 <|
      CycleCode.dead_cons dead2167 <|
      CycleCode.dead_cons dead2170 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S4N0.RA1891
