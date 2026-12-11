/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S4N0.RA1891.Base
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1466
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1495
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1564
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1631
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1637
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1644
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1735
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1739
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1867
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1891
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1954
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2013
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2033
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2039
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2042
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2044
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2076
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2132
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2133
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2136
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2143
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2163
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2166
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2173
public import Solution.Theory.Chunks9

/-!
# The refutation of $1891_{3013}$, part 2174
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S4N0.RA1891

open Cslib.RelationAlgebra

/-- The lemmas of part 2174. -/
def lemmas2174 : List CycleCode.ChunkLemma :=
  [⟨7, 0o331144030434130340413301340331014130440413340204331420, 0, 1, 3, 2, [0x01203462715,
    0x11125014376, 0x20773501426, 0x31010234567], [0, 1, 2, 3]⟩,
   ⟨8, 0o441143340234314420341341330444314440113431410333134130134433310, 0, 1, 2, 4,
    [0x41628543710, 0x51072351648, 0x61254327801, 0x70100013684, 0x80638724501, 0x90442587301,
    0xa0618534072, 0xb0505827143, 0xc0787105243, 0xd0608751243, 0xe0234105827, 0xf1628574601,
    0x100648527601, 0x111232754801, 0x120347328501, 0x130073152408, 0x141638524701,
    0x150137245180, 0x160062417058, 0x171141573280, 0x180023145708, 0x191658742601], [0, 1, 2, 3,
    4, 5, 4, 5, 6, 6, 7, 7, 8, 8, 9, 9, 10, 11, 12, 13, 14, 3, 15, 3, 16, 17, 16, 18, 19, 20, 21,
    20]⟩,
   ⟨8, 0o133143410132344310133143310214412320121433110433414240144441310, 0, 1, 2, 3,
    [0xa1618257064, 0xc1786102475, 0xe1257102846, 0x81658647201, 0x91474286501, 0xd1608621475,
    0x170171265480, 0x181045172608, 0x40648275610, 0xb1502846175, 0x110254627801], [0, 1, 2, 3, 4,
    5, 6, 7, 8, 9, 5, 10, 3]⟩,
   ⟨8, 0o421433440411431240123311110443341240133343410433333340141133310, 0, 1, 4, 2,
    [0x141668237410, 0xa0608267143, 0xc0784012376, 0xe0267012834, 0x120374638210, 0x150164372081,
    0x71100050482, 0x80668437210, 0x41638276401, 0x61227634810, 0x90473284610, 0x171170246381,
    0xb0512834076, 0xd0618420376, 0x111263427810, 0x130046023718, 0x180036072418], [0, 1, 2, 3, 4,
    5, 1, 2, 3, 6, 6, 6, 6, 7, 8, 9, 10, 9, 10, 11, 12, 13, 14, 15, 16, 12, 13, 15, 16]⟩,
   ⟨8, 0o331134430134443310132441310331414330234342320144441310143444410, 0, 1, 2, 3,
    [0xa1618643075, 0xb1506857134, 0x40658634710, 0xe1243106857, 0x110245763801, 0x60263457801,
    0x121337458601, 0x131074165308, 0xc1787106534, 0xd1608761534, 0x1a0782716503, 0x91435687401,
    0x140648653701, 0x151147536180, 0x170131674580, 0x181054136708, 0x81648753601], [0, 1, 2, 3,
    4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 0, 1, 5, 6, 7, 8, 9, 16, 11, 12, 13, 14, 15]⟩,
   ⟨8, 0o341231230141433410144311410413321440334344130431333340123134310, 0, 1, 4, 2,
    [0xa0608253164, 0xe0253012846, 0x120336548210, 0xc0786012435, 0x141658243610, 0x150156432081,
    0x41648235601, 0x61223546810, 0xb0512846035, 0x111254623810, 0x130065024318, 0xd0618620435,
    0x171130265481, 0x180045032618], [0, 0, 0, 1, 1, 1, 2, 2, 3, 3, 4, 5, 6, 7, 8, 8, 9, 9, 10,
    10, 11, 12, 13]⟩,
   ⟨8, 0o432212140414113340134342110443324340143114410332133430113433310, 0, 1, 2, 4,
    [0x41648536210, 0x1b1100170284, 0x61253642801, 0xa0618563024, 0xe0263105842, 0x120332648501,
    0xb0505842136, 0x111264253801, 0x130026154308, 0x90434582601, 0xc0782105436, 0x150162435180,
    0xd0608251436, 0x180046135208], [0, 1, 2, 1, 3, 3, 4, 4, 5, 6, 7, 8, 9, 10, 10, 11, 12, 13]⟩]

/-- The networks of the lemmas of part 2174 are well formed and occur in no representation. -/
theorem dead2174 : ∀ p ∈ lemmas2174.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunkW _
    (auts := auts)
    (prev :=
      [lemmas1466.map (fun l => (l.n, l.code)),
       lemmas1495.map (fun l => (l.n, l.code)),
       lemmas1564.map (fun l => (l.n, l.code)),
       lemmas1631.map (fun l => (l.n, l.code)),
       lemmas1637.map (fun l => (l.n, l.code)),
       lemmas1644.map (fun l => (l.n, l.code)),
       lemmas1735.map (fun l => (l.n, l.code)),
       lemmas1739.map (fun l => (l.n, l.code)),
       lemmas1867.map (fun l => (l.n, l.code)),
       lemmas1891.map (fun l => (l.n, l.code)),
       lemmas1954.map (fun l => (l.n, l.code)),
       lemmas2013.map (fun l => (l.n, l.code)),
       lemmas2033.map (fun l => (l.n, l.code)),
       lemmas2039.map (fun l => (l.n, l.code)),
       lemmas2042.map (fun l => (l.n, l.code)),
       lemmas2044.map (fun l => (l.n, l.code)),
       lemmas2076.map (fun l => (l.n, l.code)),
       lemmas2132.map (fun l => (l.n, l.code)),
       lemmas2133.map (fun l => (l.n, l.code)),
       lemmas2136.map (fun l => (l.n, l.code)),
       lemmas2143.map (fun l => (l.n, l.code)),
       lemmas2163.map (fun l => (l.n, l.code)),
       lemmas2166.map (fun l => (l.n, l.code)),
       lemmas2173.map (fun l => (l.n, l.code))])
    (refs :=
      [(23, 0), (12, 3), (21, 4), (22, 19), (23, 1), (0, 30), (11, 10), (9, 5), (15, 23), (8, 31),
       (3, 21), (18, 1), (13, 21), (17, 31), (10, 25), (4, 18), (1, 21), (20, 26), (5, 5),
       (10, 16), (15, 24), (14, 29), (6, 9), (2, 27), (10, 15), (19, 6), (16, 1), (7, 6)])
    (imports :=
      [(8, 0o143342410314144430411433140133434110333411330212443320144343110),
       (8, 0o333143130413414340241433120442313440314441430413142140114334110),
       (8, 0o313214430313431130314433130234423120344144330134344410141344310),
       (8, 0o234413220314434330413134140341444130341143430423311440124341210),
       (8, 0o113134410312432130433433140313412330114343110444343140142344410),
       (8, 0o313431430114431110313323130424344140133343210431334340141233310),
       (8, 0o431333440331143330114411310314431130444314140233444420143144310),
       (5, 0o114400010434000140430004340100044310),
       (8, 0o311443130113424110414331140413343140334444130433233340114334310),
       (8, 0o433143440114133310444433140332414430133414310313342330143343110),
       (8, 0o431413340111233310434411140431141340314124330333341130433114340),
       (8, 0o423313340414334240334113130434134340311134330413314140434111140),
       (8, 0o342133130334411430133412310433314340134343310413143340411134140),
       (8, 0o234133320344331330434114440313414330341334130413313440431141140),
       (8, 0o413421140433141140134333310423343340114214210331433130411334340),
       (8, 0o413344440141323110342343430134431410443432340314234430143443110),
       (8, 0o134133410433124340142434310433313440433312340413243340144333110),
       (8, 0o113324110313444130314443130433433140143244310234443420114443310),
       (8, 0o144133410143433410134314410313313330124344110433333240143134310),
       (8, 0o134413310141433310334144430134441310433144340313314330233443120),
       (8, 0o431314140144123310143341410334434430143113310444234440113443410),
       (8, 0o114413310414333140413334140343344130314133430413333140233334120),
       (8, 0o331442430434313340413331340313444130343433130422133440143343210),
       (8, 0o341334430441431440331331430131431310144341310444331440241344420),
       (8, 0o134143310144133310433144440313314330444413140333313430233434320),
       (8, 0o334123430144323310133444410344314330444233440313244430143434110),
       (8, 0o113312410314242130433413140441334340134123410432441340442134340),
       (6, 0o214340020113200110424004140430033240100424310)])
    (CycleCode.dead_cons dead1466 <|
      CycleCode.dead_cons dead1495 <|
      CycleCode.dead_cons dead1564 <|
      CycleCode.dead_cons dead1631 <|
      CycleCode.dead_cons dead1637 <|
      CycleCode.dead_cons dead1644 <|
      CycleCode.dead_cons dead1735 <|
      CycleCode.dead_cons dead1739 <|
      CycleCode.dead_cons dead1867 <|
      CycleCode.dead_cons dead1891 <|
      CycleCode.dead_cons dead1954 <|
      CycleCode.dead_cons dead2013 <|
      CycleCode.dead_cons dead2033 <|
      CycleCode.dead_cons dead2039 <|
      CycleCode.dead_cons dead2042 <|
      CycleCode.dead_cons dead2044 <|
      CycleCode.dead_cons dead2076 <|
      CycleCode.dead_cons dead2132 <|
      CycleCode.dead_cons dead2133 <|
      CycleCode.dead_cons dead2136 <|
      CycleCode.dead_cons dead2143 <|
      CycleCode.dead_cons dead2163 <|
      CycleCode.dead_cons dead2166 <|
      CycleCode.dead_cons dead2173 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S4N0.RA1891
