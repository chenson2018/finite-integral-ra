/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S4N0.RA1891.Base
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part669
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part708
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part851
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1003
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1004
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1188
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1226
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1270
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1282
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1307
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1490
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1589
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1847
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1891
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2011
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2015
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2217
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2221
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2223
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2235
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2258
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2345
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2388
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2498
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2576
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2606
public import Solution.Theory.Chunks9

/-!
# The refutation of $1891_{3013}$, part 2608
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S4N0.RA1891

open Cslib.RelationAlgebra

/-- The lemmas of part 2608. -/
def lemmas2608 : List CycleCode.ChunkLemma :=
  [⟨8, 0o414313340113444110444134140331433430144144310233411420134344310, 0, 1, 2, 4,
    [0x00242037865, 0x10163240185, 0x21140673285, 0x30075263408, 0x41130264785, 0x50176543280],
    [0, 1, 2, 3, 4, 5]⟩,
   ⟨8, 0o144333110343133430113424410433333140144313310413343440213234120, 0, 1, 3, 2,
    [0x61117465082, 0x01275143862, 0x20171634582, 0x40141567382, 0x31032564718, 0x51136274581],
    [0, 1, 2, 3, 4, 5]⟩,
   ⟨8, 0o311334230314431130314441130343334130142344410334343430221432320, 0, 1, 3, 2,
    [0x70136041287, 0x01263125847, 0x20161452387, 0x40121346587, 0x31057342618, 0x51154762381],
    [0, 1, 2, 3, 4, 5]⟩,
   ⟨8, 0o144334210443132440331114430433233340142311310424313440222122220, 0, 1, 4, 4,
    [0x81334658271, 0x90114756380, 0xa0332468517, 0xb0354268317, 0xc1434786251, 0xd1443286571,
    0xe0300078651, 0xf0400083651, 0x100783742516, 0x111534872561], [0, 1, 2, 3, 4, 5, 6, 7, 8,
    9]⟩,
   ⟨8, 0o412134340411331140123442110412311240244333120444342440331434430, 0, 1, 4, 3,
    [0x120512875406, 0x130501864257, 0x140021375608, 0x150668210357, 0x160782106475,
    0xf0400082760], [0, 1, 2, 0, 3, 4, 5, 1]⟩,
   ⟨8, 0o143314410213313420411333140134333110441131340324134430143331210, 0, 1, 4, 2,
    [0x171542875610, 0x180002704318, 0x191784723015, 0x1a1000005378], [0, 1, 2, 0, 3]⟩,
   ⟨8, 0o331334130224134320114321210433234140141314310424333440114221210, 0, 1, 3, 3,
    [0x1b0071350268, 0x1a0000017068], [0, 1]⟩,
   ⟨8, 0o341224130313114430412131140343423130344212430434113440114344310, 0, 1, 3, 3,
    [0xf1400082410, 0xe1100064183, 0x1c0103164782, 0xf0300058174, 0x1d0412685307, 0x1e1356438207,
    0x1f1114532680, 0x201226315807, 0x210425384670, 0xf1100062183, 0x220332658407, 0x230435486207,
    0x240608635270], [0, 0, 1, 1, 0, 0, 2, 3, 0, 0, 0, 4, 5, 6, 6, 7, 8, 9, 10, 11, 12]⟩]

/-- The networks of the lemmas of part 2608 are well formed and occur in no representation. -/
theorem dead2608 : ∀ p ∈ lemmas2608.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunkW _
    (auts := auts)
    (prev :=
      [lemmas669.map (fun l => (l.n, l.code)),
       lemmas708.map (fun l => (l.n, l.code)),
       lemmas851.map (fun l => (l.n, l.code)),
       lemmas1003.map (fun l => (l.n, l.code)),
       lemmas1004.map (fun l => (l.n, l.code)),
       lemmas1188.map (fun l => (l.n, l.code)),
       lemmas1226.map (fun l => (l.n, l.code)),
       lemmas1270.map (fun l => (l.n, l.code)),
       lemmas1282.map (fun l => (l.n, l.code)),
       lemmas1307.map (fun l => (l.n, l.code)),
       lemmas1490.map (fun l => (l.n, l.code)),
       lemmas1589.map (fun l => (l.n, l.code)),
       lemmas1847.map (fun l => (l.n, l.code)),
       lemmas1891.map (fun l => (l.n, l.code)),
       lemmas2011.map (fun l => (l.n, l.code)),
       lemmas2015.map (fun l => (l.n, l.code)),
       lemmas2217.map (fun l => (l.n, l.code)),
       lemmas2221.map (fun l => (l.n, l.code)),
       lemmas2223.map (fun l => (l.n, l.code)),
       lemmas2235.map (fun l => (l.n, l.code)),
       lemmas2258.map (fun l => (l.n, l.code)),
       lemmas2345.map (fun l => (l.n, l.code)),
       lemmas2388.map (fun l => (l.n, l.code)),
       lemmas2498.map (fun l => (l.n, l.code)),
       lemmas2576.map (fun l => (l.n, l.code)),
       lemmas2606.map (fun l => (l.n, l.code))])
    (refs :=
      [(25, 1), (21, 8), (19, 17), (1, 10), (14, 14), (0, 28), (21, 2), (21, 9), (8, 20),
       (10, 16), (5, 28), (7, 9), (17, 18), (6, 12), (13, 5), (23, 0), (25, 8), (16, 11),
       (22, 17), (20, 14), (25, 10), (12, 27), (11, 9), (25, 12), (9, 14), (11, 11), (24, 6),
       (25, 28), (18, 9), (3, 31), (4, 0), (25, 25), (4, 2), (4, 3), (4, 4), (2, 21), (15, 8)])
    (imports :=
      [(8, 0o343411430311244430432433140313441330141122110221443420144341210),
       (8, 0o341441130134414410332241330412444340123442110411122240214443120),
       (8, 0o313442330343424130343213430411143440113443110232221120234113320),
       (8, 0o114343110414432140413324140314234130342443130413334440212222120),
       (8, 0o314442330433424140341234330131143410323441330112221210234313120),
       (8, 0o414311340113424110444234140332433430124144310231222220234344320),
       (8, 0o444322340313124430314144130441133140224214420412211240234414120),
       (8, 0o423412340113423210323323130341143230324143430132231210233214320),
       (8, 0o344114330341434430311144430113111110223141120434313240334413330),
       (8, 0o341344230434412440413121340431134140342443330124111410422212240),
       (8, 0o143134310312143430413343140443112140142313410144433410433412440),
       (8, 0o314231430341434130121434410133121210142341310431343440444312340),
       (8, 0o341414330313444430114331110322343130134144210134432310134334310),
       (8, 0o341343430114443410211431120322334130314441230313442130343334130),
       (5, 0o114400010434000140430004340100044310), (5, 0o114400010334000130430004340100044310),
       (8, 0o221214120341343230434411440333421330141134310144443410313141430),
       (8, 0o324144330134434210222134320431314240113442310314311130434333140),
       (8, 0o434423340133143310313444330123443110144213210313443430133444110),
       (8, 0o341344330332444430431331340134432310112441310334434130134342310),
       (8, 0o423334140444333240121433410143334210441331440114343410413331140),
       (8, 0o133114410134331310442333340344414430443132440214334420141343110),
       (8, 0o134133310443133340332444430133413310144312310213343420133444110),
       (8, 0o414313440211442120114234110313331130244144120143423410142334410),
       (7, 0o123432010433420240311403330141043110420341440202241220),
       (8, 0o112232410441433140143332410324121430131343210142334310443311440),
       (5, 0o413300040134000110430003340100034310),
       (8, 0o433133140431433340111443310242111120243341420133342410113413310),
       (8, 0o414413340433233140134344310134143310144124310123334410133414210),
       (8, 0o413141440112332110333433130143112310134433410421343340142314210),
       (8, 0o431124340144134310433311440343214330143213410424333440134123210),
       (8, 0o413314140343133130124143410443333240114114410334313130413434340),
       (8, 0o143214210414434440313323130141324110243143420414331440124233110),
       (8, 0o231412320124343310433241240434344340114133310342424130133434410),
       (8, 0o331434230124432310331431230143444310134341410414343340122344110),
       (8, 0o134334210413234340114414110443433140143324410324343430124143210),
       (7, 0o342443030331340430132402310243041320230432420103443310)])
    (CycleCode.dead_cons dead669 <|
      CycleCode.dead_cons dead708 <|
      CycleCode.dead_cons dead851 <|
      CycleCode.dead_cons dead1003 <|
      CycleCode.dead_cons dead1004 <|
      CycleCode.dead_cons dead1188 <|
      CycleCode.dead_cons dead1226 <|
      CycleCode.dead_cons dead1270 <|
      CycleCode.dead_cons dead1282 <|
      CycleCode.dead_cons dead1307 <|
      CycleCode.dead_cons dead1490 <|
      CycleCode.dead_cons dead1589 <|
      CycleCode.dead_cons dead1847 <|
      CycleCode.dead_cons dead1891 <|
      CycleCode.dead_cons dead2011 <|
      CycleCode.dead_cons dead2015 <|
      CycleCode.dead_cons dead2217 <|
      CycleCode.dead_cons dead2221 <|
      CycleCode.dead_cons dead2223 <|
      CycleCode.dead_cons dead2235 <|
      CycleCode.dead_cons dead2258 <|
      CycleCode.dead_cons dead2345 <|
      CycleCode.dead_cons dead2388 <|
      CycleCode.dead_cons dead2498 <|
      CycleCode.dead_cons dead2576 <|
      CycleCode.dead_cons dead2606 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S4N0.RA1891
