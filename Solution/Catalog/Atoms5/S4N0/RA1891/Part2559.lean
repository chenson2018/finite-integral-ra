/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S4N0.RA1891.Base
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part221
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part223
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part229
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part478
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part621
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1013
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1221
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1231
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1268
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1274
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1345
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1385
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1417
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1424
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1518
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1664
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1704
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1718
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1836
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1874
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1877
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1891
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2000
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2058
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2201
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2241
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2250
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2333
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2398
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2428
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2498
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2515
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2537
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2556
public import Solution.Theory.Chunks9

/-!
# The refutation of $1891_{3013}$, part 2559
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S4N0.RA1891

open Cslib.RelationAlgebra

/-- The lemmas of part 2559. -/
def lemmas2559 : List CycleCode.ChunkLemma :=
  [⟨8, 0o413124440343433130123443410333413230141243310444343440143441410, 0, 1, 3, 4,
    [0x01100462081, 0x10374658210, 0x21100210486, 0x30200054810, 0x41221603845], [0, 0, 1, 0, 0,
    2, 2, 3, 4, 4, 3, 3]⟩,
   ⟨8, 0o323443330111344210321133130314441230343431130443414440134343410, 0, 1, 4, 3,
    [0x01100372180, 0x21100201387, 0x30300068310, 0x50100106487], [0, 1, 2, 3, 2]⟩,
   ⟨8, 0o441213340134344410413311340444324140133133410133434310134133310, 0, 1, 4, 3,
    [0x61510862574, 0x21100601483, 0x71572814650, 0x01100436180, 0x31200074810, 0x81200074810,
    0x91106271485, 0x31300058621], [0, 1, 2, 3, 4, 5, 6, 1, 4, 4, 7, 4]⟩,
   ⟨8, 0o432324140411431340143342110334431430133243310414334340111443110, 0, 1, 3, 4,
    [0x80200045810, 0xa1310728543, 0x20400785103, 0x01200176805, 0xb0315728043, 0xc1200534801,
    0xd0030564128, 0xe0608475132, 0xf1414085732, 0x30200045810], [0, 0, 1, 2, 1, 2, 1, 3, 4, 4, 4,
    0, 0, 5, 5, 3, 6, 6, 0, 7, 2, 7, 3, 8, 8, 9, 9]⟩,
   ⟨8, 0o134214410424343340434334240431324340314134330444431140143334410, 0, 1, 4, 3,
    [0x01100652180, 0x101315238067, 0x111446285701, 0x21100201685, 0x120505841076, 0x31100010485,
    0x130030456128, 0x141787246501, 0x151536875210, 0x161526857310, 0x170021635708,
    0x180047610528, 0x01200430812, 0x81400084572, 0x30300078610, 0x191532875601, 0xc1200657810,
    0x1a1320538164, 0x1b0131602785], [0, 1, 2, 3, 4, 5, 5, 3, 6, 0, 7, 0, 8, 0, 7, 0, 9, 10, 3, 4,
    5, 5, 3, 11, 12, 12, 13, 14, 13, 15, 16, 14, 17, 13, 14, 13, 16, 14, 18]⟩,
   ⟨8, 0o331144130441433340333441430223411320434443240314343330113444110, 0, 1, 3, 4,
    [0x21100510486, 0xc0200356810, 0x31300068310, 0x80200020863, 0x81300068310, 0x81100073085,
    0x31100001286, 0x1c0113726085, 0x1d0013720658], [0, 1, 2, 2, 3, 2, 2, 2, 3, 3, 4, 4, 5, 4, 4,
    4, 4, 4, 4, 0, 1, 6, 0, 6, 6, 7, 8, 6, 5, 2, 2]⟩,
   ⟨8, 0o432431340413144340211222120434343140333311330141424310134233410, 0, 1, 4, 3,
    [0x80300068410, 0x31100010783, 0x30300068410, 0x20400284013], [0, 1, 2, 3]⟩,
   ⟨8, 0o443314340334214430413333340114434110212123120444134140134342410, 0, 1, 4, 3,
    [0x30300028710, 0x191564825701, 0x01100754180, 0x1e1780153672, 0x21100401785, 0x1f1786051327,
    0xc1200752810], [0, 0, 1, 2, 3, 2, 4, 5, 6, 6, 1]⟩,
   ⟨8, 0o344133430431144440333334330414111340221313120443434240144311410, 0, 1, 3, 4,
    [0x200102467185, 0x00100725180, 0x01000607538, 0x210307148526, 0x221304718562, 0x01100756081,
    0x231571820365, 0x20100501782], [0, 1, 0, 1, 2, 3, 4, 5, 6, 7, 3, 5, 6, 7, 4]⟩]

/-- The networks of the lemmas of part 2559 are well formed and occur in no representation. -/
theorem dead2559 : ∀ p ∈ lemmas2559.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunkW _
    (auts := auts)
    (prev :=
      [lemmas221.map (fun l => (l.n, l.code)),
       lemmas223.map (fun l => (l.n, l.code)),
       lemmas229.map (fun l => (l.n, l.code)),
       lemmas478.map (fun l => (l.n, l.code)),
       lemmas621.map (fun l => (l.n, l.code)),
       lemmas1013.map (fun l => (l.n, l.code)),
       lemmas1221.map (fun l => (l.n, l.code)),
       lemmas1231.map (fun l => (l.n, l.code)),
       lemmas1268.map (fun l => (l.n, l.code)),
       lemmas1274.map (fun l => (l.n, l.code)),
       lemmas1345.map (fun l => (l.n, l.code)),
       lemmas1385.map (fun l => (l.n, l.code)),
       lemmas1417.map (fun l => (l.n, l.code)),
       lemmas1424.map (fun l => (l.n, l.code)),
       lemmas1518.map (fun l => (l.n, l.code)),
       lemmas1664.map (fun l => (l.n, l.code)),
       lemmas1704.map (fun l => (l.n, l.code)),
       lemmas1718.map (fun l => (l.n, l.code)),
       lemmas1836.map (fun l => (l.n, l.code)),
       lemmas1874.map (fun l => (l.n, l.code)),
       lemmas1877.map (fun l => (l.n, l.code)),
       lemmas1891.map (fun l => (l.n, l.code)),
       lemmas2000.map (fun l => (l.n, l.code)),
       lemmas2058.map (fun l => (l.n, l.code)),
       lemmas2201.map (fun l => (l.n, l.code)),
       lemmas2241.map (fun l => (l.n, l.code)),
       lemmas2250.map (fun l => (l.n, l.code)),
       lemmas2333.map (fun l => (l.n, l.code)),
       lemmas2398.map (fun l => (l.n, l.code)),
       lemmas2428.map (fun l => (l.n, l.code)),
       lemmas2498.map (fun l => (l.n, l.code)),
       lemmas2515.map (fun l => (l.n, l.code)),
       lemmas2537.map (fun l => (l.n, l.code)),
       lemmas2556.map (fun l => (l.n, l.code))])
    (refs :=
      [(31, 0), (6, 13), (33, 0), (21, 5), (1, 24), (5, 16), (16, 18), (3, 23), (30, 0), (11, 7),
       (10, 7), (18, 0), (32, 0), (14, 28), (20, 16), (19, 31), (0, 24), (13, 15), (29, 13),
       (24, 5), (7, 17), (9, 29), (8, 22), (25, 21), (23, 21), (17, 12), (27, 7), (15, 19),
       (12, 6), (4, 16), (2, 30), (8, 12), (28, 28), (26, 9), (22, 23), (12, 20)])
    (imports :=
      [(6, 0o343140030341400430313003430410011140300443130),
       (8, 0o341124430413334440314331130334413130143234310444334440144343410),
       (6, 0o334130030143400310344004430130013410300344330),
       (5, 0o114400010434000140430004340100044310),
       (8, 0o333114430413343340441343140143313410442131440344433430143432410),
       (6, 0o144330010444300440133004410330034330100333310),
       (8, 0o143144310334144430411313340413414140413411140334433130134143310),
       (8, 0o134133410113444310414234140334113130434344340133424310144314310),
       (5, 0o114400010334000130430004340100044310),
       (8, 0o344143130433411440113444310413313140344443130333143430211434320),
       (8, 0o133343410114334310214243120144134110143434410133324410444413340),
       (8, 0o344414330333414430211234320113143110334141130434123340334314330),
       (6, 0o311340030414400140433001140430034340100443310),
       (8, 0o341331130414113440413331140134434110433313340441134340213343420),
       (8, 0o341413130311442430214331120343241130343144430343433430112323410),
       (8, 0o313434330341244130431413440413241340434321140424443340134124210),
       (8, 0o431413340341434330413411440133241110344143330433343440134124310),
       (8, 0o241334120433143440131331310143433310444311440334433430113344310),
       (7, 0o443334040134330410134203310144034310430334440104324310),
       (8, 0o443413140333144430421333340434443240433111340433434340114343310),
       (8, 0o413313440131433110443333340234131420343143330443334440143313410),
       (8, 0o322441330313434230411432140413343140344441130331343430134334310),
       (8, 0o413143340431334140144433310444411440233434420133344310134343310),
       (8, 0o433414140413413340441343140324343430331141230434134340413431340),
       (8, 0o421343340144313210434331440134334310344434330443134440133334410),
       (8, 0o412433140413433140431342140413343340344341130433333440113434310),
       (8, 0o334434430433144340414334340113343110433314140314433330244333120),
       (8, 0o144322310414433440331444130444334340134241410332344330133434310),
       (8, 0o343314430141433410431133440413331340344141130344313430143334410),
       (8, 0o343134430144133410413333440143314110343313430444333440143333410),
       (8, 0o341214430142343410411331440143422110342131430324433430143342210),
       (8, 0o133424410341323330412343440414341140133232110244234320143433410),
       (8, 0o414413340113413110344234130343443430344144430433123440133344310),
       (8, 0o411334440344433130443441440131334410133343310344341330143433410),
       (8, 0o131443310332441330433441340343342330144443410343443430131434410),
       (8, 0o434314340331234330442114340321431430134122210144311310334144430)])
    (CycleCode.dead_cons dead221 <|
      CycleCode.dead_cons dead223 <|
      CycleCode.dead_cons dead229 <|
      CycleCode.dead_cons dead478 <|
      CycleCode.dead_cons dead621 <|
      CycleCode.dead_cons dead1013 <|
      CycleCode.dead_cons dead1221 <|
      CycleCode.dead_cons dead1231 <|
      CycleCode.dead_cons dead1268 <|
      CycleCode.dead_cons dead1274 <|
      CycleCode.dead_cons dead1345 <|
      CycleCode.dead_cons dead1385 <|
      CycleCode.dead_cons dead1417 <|
      CycleCode.dead_cons dead1424 <|
      CycleCode.dead_cons dead1518 <|
      CycleCode.dead_cons dead1664 <|
      CycleCode.dead_cons dead1704 <|
      CycleCode.dead_cons dead1718 <|
      CycleCode.dead_cons dead1836 <|
      CycleCode.dead_cons dead1874 <|
      CycleCode.dead_cons dead1877 <|
      CycleCode.dead_cons dead1891 <|
      CycleCode.dead_cons dead2000 <|
      CycleCode.dead_cons dead2058 <|
      CycleCode.dead_cons dead2201 <|
      CycleCode.dead_cons dead2241 <|
      CycleCode.dead_cons dead2250 <|
      CycleCode.dead_cons dead2333 <|
      CycleCode.dead_cons dead2398 <|
      CycleCode.dead_cons dead2428 <|
      CycleCode.dead_cons dead2498 <|
      CycleCode.dead_cons dead2515 <|
      CycleCode.dead_cons dead2537 <|
      CycleCode.dead_cons dead2556 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S4N0.RA1891
