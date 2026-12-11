/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S4N0.RA1891.Base
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part997
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1303
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1891
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2410
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2499
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2551
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2558
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2576
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2580
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2613
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2616
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2618
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2622
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2625
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2629
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2631
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2636
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2638
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2640
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2643
public import Solution.Theory.Chunks9

/-!
# The refutation of $1891_{3013}$, part 2644
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S4N0.RA1891

open Cslib.RelationAlgebra

/-- The lemmas of part 2644. -/
def lemmas2644 : List CycleCode.ChunkLemma :=
  [⟨8, 0o434231140434331340124344310441124240134334410411331340411414140, 0, 1, 1, 2,
    [0x00000742608, 0x10658632471, 0x21784671523, 0x30476285314, 0x40782634571], [0, 0, 1, 0, 0,
    2, 3, 4]⟩,
   ⟨8, 0o432214440411433340231342120212421320441141140314332430143441110, 0, 1, 3, 4,
    [0x51200075801, 0x61557842316, 0x70014537608, 0x50000031058, 0x50200065810], [0, 1, 2, 0, 3,
    3, 4]⟩,
   ⟨8, 0o413423140443133140334443430434343340414214340323344130113434210, 0, 1, 4, 2,
    [0x81100007684, 0x91787135064, 0xa1120573184, 0x51200036870, 0xb1361048723, 0xc0027350148,
    0xd1062371048, 0xe1061723048], [0, 1, 2, 3, 0, 4, 5, 3, 6, 7, 6]⟩,
   ⟨8, 0o231341120311432330144421110232331420132444310311342330212232120, 0, 1, 4, 4,
    [0xf1784502731, 0x50300038271, 0x100400085271, 0x110256247831, 0x121027316458, 0x80300058271,
    0x50300018723, 0x81200023871, 0x100100032685, 0x130618764523, 0x140784561723, 0x151556847132,
    0x161206325817], [0, 1, 2, 0, 2, 3, 1, 4, 5, 6, 7, 5, 8, 8, 9, 10, 11, 12]⟩,
   ⟨8, 0o133443310133414310211443320434443140333441330413144340234443120, 0, 1, 3, 2,
    [0x171147610283, 0x180076512048, 0x190303728416, 0x1a1557804263, 0x1b0787304216,
    0x1c0220473861, 0x1d0404081256, 0x50200034820, 0x1e1102470683], [0, 1, 2, 3, 4, 5, 6, 7, 8]⟩]

/-- The networks of the lemmas of part 2644 are well formed and occur in no representation. -/
theorem dead2644 : ∀ p ∈ lemmas2644.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunkW _
    (auts := auts)
    (prev :=
      [lemmas997.map (fun l => (l.n, l.code)),
       lemmas1303.map (fun l => (l.n, l.code)),
       lemmas1891.map (fun l => (l.n, l.code)),
       lemmas2410.map (fun l => (l.n, l.code)),
       lemmas2499.map (fun l => (l.n, l.code)),
       lemmas2551.map (fun l => (l.n, l.code)),
       lemmas2558.map (fun l => (l.n, l.code)),
       lemmas2576.map (fun l => (l.n, l.code)),
       lemmas2580.map (fun l => (l.n, l.code)),
       lemmas2613.map (fun l => (l.n, l.code)),
       lemmas2616.map (fun l => (l.n, l.code)),
       lemmas2618.map (fun l => (l.n, l.code)),
       lemmas2622.map (fun l => (l.n, l.code)),
       lemmas2625.map (fun l => (l.n, l.code)),
       lemmas2629.map (fun l => (l.n, l.code)),
       lemmas2631.map (fun l => (l.n, l.code)),
       lemmas2636.map (fun l => (l.n, l.code)),
       lemmas2638.map (fun l => (l.n, l.code)),
       lemmas2640.map (fun l => (l.n, l.code)),
       lemmas2643.map (fun l => (l.n, l.code))])
    (refs :=
      [(1, 15), (4, 21), (19, 0), (11, 0), (4, 22), (7, 6), (19, 1), (12, 19), (9, 4), (14, 1),
       (19, 6), (18, 12), (19, 7), (13, 10), (13, 11), (0, 19), (2, 5), (16, 2), (18, 4),
       (10, 14), (0, 20), (10, 15), (19, 8), (17, 14), (19, 9), (5, 9), (15, 28), (6, 22), (8, 9),
       (3, 14), (14, 23)])
    (imports :=
      [(6, 0o434120040431200340312004330120011110100222210),
       (8, 0o142413310312432430433432140142342310434143440413342340132334110),
       (8, 0o344212430431133440343434330144221410434113440322344330143324210),
       (8, 0o434321440334433330441444340112234410231241120341342330143421410),
       (8, 0o431234240314434330434431140422324340141344210334342430124331310),
       (5, 0o413300040134000110430003340100034310),
       (8, 0o412144340421233140141332210122111410343421230314332430433313140),
       (8, 0o234431420222141320334434230211142320441314140341441430341311430),
       (5, 0o143400010344000430430003440100044310),
       (8, 0o421134340431134240131431310434311340334311330444344340334334430),
       (8, 0o232342420313134330143142110342433430113413410232312120144443310),
       (8, 0o443131440132441410431233340144312310121341410231424220341331330),
       (8, 0o244233220411332440341414130443221440134331410423343340122124210),
       (8, 0o143443110324242430313323230414244140132423110433434340112222310),
       (8, 0o431443140441132340231411420324241330332411230433344340112122310),
       (8, 0o313113330144122110234333420112214310314114130413232140432324140),
       (5, 0o114400010434000140430004340100044310),
       (8, 0o341324430412113440341131130142232410131211410444112340343321430),
       (8, 0o314343430412141140412314140423332140143412210133433410141133310),
       (8, 0o413243340114144110213433120134124110132413310443444340134312410),
       (8, 0o411434440112132110343441130324142430133313210434344340142413310),
       (8, 0o421433340112413210313331130122442110143343210443132440133343410),
       (8, 0o221232120134142210133441310334324330234313320342444330112434410),
       (8, 0o443341340144313410133443410232434320144433310141142410133444410),
       (8, 0o133433110114434310414243140424244140131344210433324340114421310),
       (8, 0o331342430431433340413311340134431110423443340432334240143143310),
       (8, 0o433211140144313310431313440313424330443131140341133430413143440),
       (8, 0o123112310433431240343333330412413440343143130442332440131343410),
       (8, 0o134314410433342340344344330411333440233134120324431330142433210),
       (7, 0o414323040321440130224404220441031240140244410103441410),
       (7, 0o431334040434330340411301340344034130440331440104334410)])
    (CycleCode.dead_cons dead997 <|
      CycleCode.dead_cons dead1303 <|
      CycleCode.dead_cons dead1891 <|
      CycleCode.dead_cons dead2410 <|
      CycleCode.dead_cons dead2499 <|
      CycleCode.dead_cons dead2551 <|
      CycleCode.dead_cons dead2558 <|
      CycleCode.dead_cons dead2576 <|
      CycleCode.dead_cons dead2580 <|
      CycleCode.dead_cons dead2613 <|
      CycleCode.dead_cons dead2616 <|
      CycleCode.dead_cons dead2618 <|
      CycleCode.dead_cons dead2622 <|
      CycleCode.dead_cons dead2625 <|
      CycleCode.dead_cons dead2629 <|
      CycleCode.dead_cons dead2631 <|
      CycleCode.dead_cons dead2636 <|
      CycleCode.dead_cons dead2638 <|
      CycleCode.dead_cons dead2640 <|
      CycleCode.dead_cons dead2643 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S4N0.RA1891
