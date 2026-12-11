/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S4N0.RA1891.Base
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part987
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1000
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1523
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1727
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1852
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1891
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1955
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2082
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2225
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2300
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2428
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2498
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2502
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2503
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2507
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2558
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2562
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2576
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2577
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2606
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2613
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2617
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2619
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2623
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2626
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2630
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2631
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2635
public import Solution.Theory.Chunks9

/-!
# The refutation of $1891_{3013}$, part 2636
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S4N0.RA1891

open Cslib.RelationAlgebra

/-- The lemmas of part 2636. -/
def lemmas2636 : List CycleCode.ChunkLemma :=
  [⟨8, 0o133344410431141340414313340413131140344414130334433430241114320, 0, 1, 2, 3,
    [0x00135016487, 0x10061435708, 0x20146310587, 0x31235274810, 0x40156041287, 0x51105134687,
    0x61062173548], [0, 1, 2, 3, 4, 5, 6, 0, 1]⟩,
   ⟨8, 0o431334140421324340444111240313431430141334110344213430414141440, 0, 1, 1, 3,
    [0x70526873051, 0x81167513082, 0x90204527816, 0xa1300028751, 0xb0787346251, 0xc1608364751,
    0xd0536874251, 0xe0400087451, 0xf0507863251, 0x101542837651, 0x110043752168], [0, 1, 2, 3, 4,
    3, 5, 6, 7, 7, 8, 5, 7, 7, 9, 10]⟩,
   ⟨8, 0o341324430412113440341131130142232410131211410444112340343321430, 0, 1, 3, 4,
    [0x121261547830, 0x131101365487, 0x141107613485, 0x150163701485], [0, 1, 2, 3]⟩,
   ⟨8, 0o431342240334341330114321310444334140311434430112434110321231130, 0, 1, 1, 3,
    [0x161648765321, 0x171245376812, 0xa1400087653, 0x180017542368, 0xa1300058621, 0x191065421378,
    0x1a1323568147, 0x1b1658347621, 0x1c0126714385, 0x1d0030127648], [0, 1, 2, 3, 4, 4, 5, 6, 7,
    8, 9]⟩,
   ⟨8, 0o311312430344124130344231430331134430221114320242221220244311420, 0, 1, 3, 3,
    [0x1e1056370418, 0x1f0557803614, 0x200200062840, 0x210202671843, 0x220576840531], [0, 1, 2, 3,
    4]⟩,
   ⟨8, 0o413244240332234130121443310134322210222421320324344230124432210, 0, 1, 3, 3,
    [0xa1300068401, 0x231100054786, 0xf0506875410, 0x241076450138, 0x251315768240, 0x261317568240,
    0x231400084610, 0xa1300048610, 0x271658612743], [0, 1, 2, 3, 0, 0, 4, 5, 6, 6, 7, 7, 6, 6, 7,
    7, 0, 1, 2, 8, 0, 0, 4, 5, 6, 6, 0, 1, 6, 7, 6, 7, 6]⟩]

/-- The networks of the lemmas of part 2636 are well formed and occur in no representation. -/
theorem dead2636 : ∀ p ∈ lemmas2636.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunkW _
    (auts := auts)
    (prev :=
      [lemmas987.map (fun l => (l.n, l.code)),
       lemmas1000.map (fun l => (l.n, l.code)),
       lemmas1523.map (fun l => (l.n, l.code)),
       lemmas1727.map (fun l => (l.n, l.code)),
       lemmas1852.map (fun l => (l.n, l.code)),
       lemmas1891.map (fun l => (l.n, l.code)),
       lemmas1955.map (fun l => (l.n, l.code)),
       lemmas2082.map (fun l => (l.n, l.code)),
       lemmas2225.map (fun l => (l.n, l.code)),
       lemmas2300.map (fun l => (l.n, l.code)),
       lemmas2428.map (fun l => (l.n, l.code)),
       lemmas2498.map (fun l => (l.n, l.code)),
       lemmas2502.map (fun l => (l.n, l.code)),
       lemmas2503.map (fun l => (l.n, l.code)),
       lemmas2507.map (fun l => (l.n, l.code)),
       lemmas2558.map (fun l => (l.n, l.code)),
       lemmas2562.map (fun l => (l.n, l.code)),
       lemmas2576.map (fun l => (l.n, l.code)),
       lemmas2577.map (fun l => (l.n, l.code)),
       lemmas2606.map (fun l => (l.n, l.code)),
       lemmas2613.map (fun l => (l.n, l.code)),
       lemmas2617.map (fun l => (l.n, l.code)),
       lemmas2619.map (fun l => (l.n, l.code)),
       lemmas2623.map (fun l => (l.n, l.code)),
       lemmas2626.map (fun l => (l.n, l.code)),
       lemmas2630.map (fun l => (l.n, l.code)),
       lemmas2631.map (fun l => (l.n, l.code)),
       lemmas2635.map (fun l => (l.n, l.code))])
    (refs :=
      [(21, 12), (27, 0), (21, 18), (7, 31), (23, 29), (24, 6), (8, 10), (26, 15), (27, 2),
       (0, 13), (20, 4), (18, 18), (3, 19), (18, 19), (17, 6), (10, 13), (18, 20), (12, 20),
       (19, 23), (20, 0), (27, 5), (19, 24), (22, 13), (22, 8), (14, 0), (9, 13), (15, 14),
       (26, 24), (27, 6), (13, 1), (2, 14), (27, 8), (11, 0), (1, 17), (25, 14), (5, 5), (16, 8),
       (4, 19), (6, 10), (27, 10)])
    (imports :=
      [(8, 0o144141310134443410211244320433414140331441330231423320133441310),
       (8, 0o431411440343423330443141440134143410312143330411214140243412120),
       (8, 0o343142330141431410441433440233411420124441310132343210131344310),
       (8, 0o144333310343341430311444430413333140241331120423443440231431220),
       (8, 0o414342340134141110123244310311334230334413130242421320131434410),
       (8, 0o123112310413334240343433130311413430414133140412341140134344110),
       (8, 0o131134410434312340334441330444314340131334410334144330142431310),
       (8, 0o313144330141442110431433440313411330144441110144443410132344410),
       (8, 0o332132430434134340131332310334414330141311310132334410144341310),
       (8, 0o414114440411232140434144140313311330444124140334313430242434320),
       (5, 0o143400010344000430430003440100044310),
       (8, 0o344112330314334430311444130214314120342131130432344440134432310),
       (7, 0o311424030144330110233201420134044310430233340104324310),
       (8, 0o143314410142342410342233430133432410143132310434423440142343310),
       (5, 0o413300040134000110430003340100034310),
       (7, 0o443334040134330410134203310144034310430334440104324310),
       (8, 0o134123410314434330341244130413314440343241130323323430144433210),
       (8, 0o314132430341414130334444430414311340334344130232144320144434310),
       (8, 0o131422410123344310432341240121243310143232210342431430144423410),
       (8, 0o414424340411233140231344120313441330423221140214333220133443110),
       (8, 0o344124430434143440121234310423114240133211210144423310143313410),
       (8, 0o233114420313144330441343140323313430241111220134433410144431310),
       (8, 0o314133330141424110344324430434311440134344310413234340134234110),
       (8, 0o131433310144243310434141440312344330434324140423412340133434210),
       (8, 0o234114320314343330141344110443114440333131430424433340433413240),
       (8, 0o444333340134143410333134330143434310124313410423413240133344210),
       (8, 0o434413340132134310434144340334342330434114340323314330134434210),
       (8, 0o111443410441334140343411430143341410332433430433343340144132310),
       (8, 0o341434430443443440213231420413343140431343140314423330143331110),
       (8, 0o113344410312131130124433110434432240413414340334344130141343310),
       (8, 0o431442140343321330414211440312443130124434110112222210411144140),
       (8, 0o113432310343321130311323430142143110423331440242232220131213410),
       (5, 0o114400010334000130430004340100044310),
       (8, 0o444231140112332410321444130231322220312331330121341110312432230),
       (8, 0o331413230144342310231231420133144310312131330423423140222312220),
       (5, 0o114400010434000140430004340100044310),
       (8, 0o341232430443423440143131410332423430124343310242212220143344410),
       (8, 0o334443130143113310313424430324343130134413210423144340413234240),
       (8, 0o334443130134342310431134340324344330134431210423414340412334240),
       (8, 0o443111240341432430423423440433211240342143330421343440122222210)])
    (CycleCode.dead_cons dead987 <|
      CycleCode.dead_cons dead1000 <|
      CycleCode.dead_cons dead1523 <|
      CycleCode.dead_cons dead1727 <|
      CycleCode.dead_cons dead1852 <|
      CycleCode.dead_cons dead1891 <|
      CycleCode.dead_cons dead1955 <|
      CycleCode.dead_cons dead2082 <|
      CycleCode.dead_cons dead2225 <|
      CycleCode.dead_cons dead2300 <|
      CycleCode.dead_cons dead2428 <|
      CycleCode.dead_cons dead2498 <|
      CycleCode.dead_cons dead2502 <|
      CycleCode.dead_cons dead2503 <|
      CycleCode.dead_cons dead2507 <|
      CycleCode.dead_cons dead2558 <|
      CycleCode.dead_cons dead2562 <|
      CycleCode.dead_cons dead2576 <|
      CycleCode.dead_cons dead2577 <|
      CycleCode.dead_cons dead2606 <|
      CycleCode.dead_cons dead2613 <|
      CycleCode.dead_cons dead2617 <|
      CycleCode.dead_cons dead2619 <|
      CycleCode.dead_cons dead2623 <|
      CycleCode.dead_cons dead2626 <|
      CycleCode.dead_cons dead2630 <|
      CycleCode.dead_cons dead2631 <|
      CycleCode.dead_cons dead2635 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S4N0.RA1891
