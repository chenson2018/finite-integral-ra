/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S4N0.RA1891.Base
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part719
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1772
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2038
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2125
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2137
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2311
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2312
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2354
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2371
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2417
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2425
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2498
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2515
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2519
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2521
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2523
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2524
public import Solution.Theory.Chunks9

/-!
# The refutation of $1891_{3013}$, part 2525
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S4N0.RA1891

open Cslib.RelationAlgebra

/-- The lemmas of part 2525. -/
def lemmas2525 : List CycleCode.ChunkLemma :=
  [⟨8, 0o143434310244332420113343410311444130114333110414331140132444110, 0, 1, 3, 3,
    [0x01336578214, 0x11400087510, 0x21200403817, 0x30424783106, 0x20200152847, 0x40002743168,
    0x51787261435, 0x61501874623], [0, 1, 2, 3, 4, 5, 6, 1, 2, 7]⟩,
   ⟨8, 0o113442410413311140134233110432443340112434310232122120241342320, 0, 1, 4, 4,
    [0x70608274536, 0x80026704358, 0x90131426587, 0xa0787634521, 0xb1628674503, 0xc0253126874,
    0xd0668512374, 0xe0467283514, 0xf1217245836, 0x100365378421, 0x110784623175], [0, 1, 2, 3, 4,
    5, 6, 7, 8, 9, 10]⟩,
   ⟨8, 0o423314140214323220213413120414134140314133130344244130313114430, 0, 1, 1, 3,
    [0x121782074613, 0x131047326018, 0x21400784103, 0x140783176024], [0, 1, 2, 3, 2]⟩,
   ⟨8, 0o342431330423124440411432240223143120431311240311243330434311140, 0, 1, 1, 4,
    [0x120785032617, 0x130023756018, 0x141787136052], [0, 1, 2]⟩]

/-- The networks of the lemmas of part 2525 are well formed and occur in no representation. -/
theorem dead2525 : ∀ p ∈ lemmas2525.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunkW _
    (auts := auts)
    (prev :=
      [lemmas719.map (fun l => (l.n, l.code)),
       lemmas1772.map (fun l => (l.n, l.code)),
       lemmas2038.map (fun l => (l.n, l.code)),
       lemmas2125.map (fun l => (l.n, l.code)),
       lemmas2137.map (fun l => (l.n, l.code)),
       lemmas2311.map (fun l => (l.n, l.code)),
       lemmas2312.map (fun l => (l.n, l.code)),
       lemmas2354.map (fun l => (l.n, l.code)),
       lemmas2371.map (fun l => (l.n, l.code)),
       lemmas2417.map (fun l => (l.n, l.code)),
       lemmas2425.map (fun l => (l.n, l.code)),
       lemmas2498.map (fun l => (l.n, l.code)),
       lemmas2515.map (fun l => (l.n, l.code)),
       lemmas2519.map (fun l => (l.n, l.code)),
       lemmas2521.map (fun l => (l.n, l.code)),
       lemmas2523.map (fun l => (l.n, l.code)),
       lemmas2524.map (fun l => (l.n, l.code))])
    (refs :=
      [(5, 24), (11, 0), (12, 0), (16, 0), (6, 10), (9, 10), (1, 3), (14, 2), (7, 5), (4, 9),
       (0, 1), (16, 1), (13, 9), (15, 3), (3, 14), (10, 10), (8, 14), (15, 4), (16, 2), (2, 15),
       (8, 16)])
    (imports :=
      [(8, 0o313411430211443120314413130343441130143144410311443430143143110),
       (5, 0o114400010334000130430004340100044310),
       (6, 0o343140030341400430313003430410011140300443130),
       (8, 0o133141310313144330144313110133213410144414310131433410234124320),
       (8, 0o134412310311433330344144130314441430143144110332314430133443310),
       (8, 0o142413310413433440431142140433243340114141310413313140133424110),
       (8, 0o144321310431431440331344330414331340314241130431334140131434310),
       (8, 0o434432140122121310434134240314142330141314110342214430311311430),
       (8, 0o343314130111342410434123140423431340412134240324413130112242210),
       (8, 0o141332410221242420311231230341431130431321440112421310242341120),
       (8, 0o134141410143142310314314430431113140132414310421431340242112220),
       (8, 0o143434110421333440113143210413341140133333110444313340213433420),
       (8, 0o324411130113444210214224120314343130111144110221424120314231230),
       (8, 0o341331130141422410243111420212231420143343110441212440312123430),
       (8, 0o134341110424123340114234210414234140314414130211224120213324120),
       (8, 0o222231120341231230431142440123121310343321230311313430411413140),
       (8, 0o431313140314142330444111140134234410214114320323414130212124220),
       (8, 0o231442420134231310331141330124444310143421210222314420141443210),
       (8, 0o113314110311444130114433110433431140133144310234443320114343310),
       (8, 0o431113340413133340433111140434113340422113340413314240433112140),
       (8, 0o134114410134434310423344340411314240331143130414331340144431110)])
    (CycleCode.dead_cons dead719 <|
      CycleCode.dead_cons dead1772 <|
      CycleCode.dead_cons dead2038 <|
      CycleCode.dead_cons dead2125 <|
      CycleCode.dead_cons dead2137 <|
      CycleCode.dead_cons dead2311 <|
      CycleCode.dead_cons dead2312 <|
      CycleCode.dead_cons dead2354 <|
      CycleCode.dead_cons dead2371 <|
      CycleCode.dead_cons dead2417 <|
      CycleCode.dead_cons dead2425 <|
      CycleCode.dead_cons dead2498 <|
      CycleCode.dead_cons dead2515 <|
      CycleCode.dead_cons dead2519 <|
      CycleCode.dead_cons dead2521 <|
      CycleCode.dead_cons dead2523 <|
      CycleCode.dead_cons dead2524 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S4N0.RA1891
