/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S4N0.RA2820.Base
public import Solution.Catalog.Atoms5.S4N0.RA2820.Part1
public import Solution.Catalog.Atoms5.S4N0.RA2820.Part2
public import Solution.Catalog.Atoms5.S4N0.RA2820.Part4
public import Solution.Catalog.Atoms5.S4N0.RA2820.Part5
public import Solution.Catalog.Atoms5.S4N0.RA2820.Part7
public import Solution.Catalog.Atoms5.S4N0.RA2820.Part8
public import Solution.Catalog.Atoms5.S4N0.RA2820.Part10
public import Solution.Catalog.Atoms5.S4N0.RA2820.Part15
public import Solution.Catalog.Atoms5.S4N0.RA2820.Part19
public import Solution.Catalog.Atoms5.S4N0.RA2820.Part20
public import Solution.Catalog.Atoms5.S4N0.RA2820.Part21
public import Solution.Catalog.Atoms5.S4N0.RA2820.Part23
public import Solution.Catalog.Atoms5.S4N0.RA2820.Part24
public import Solution.Catalog.Atoms5.S4N0.RA2820.Part25
public import Solution.Catalog.Atoms5.S4N0.RA2820.Part26
public import Solution.Catalog.Atoms5.S4N0.RA2820.Part27
public import Solution.Catalog.Atoms5.S4N0.RA2820.Part28
public import Solution.Catalog.Atoms5.S4N0.RA2820.Part37
public import Solution.Catalog.Atoms5.S4N0.RA2820.Part39
public import Solution.Catalog.Atoms5.S4N0.RA2820.Part40
public import Solution.Catalog.Atoms5.S4N0.RA2820.Part41

/-!
# The refutation of $2820_{3013}$, part 42
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S4N0.RA2820

open Cslib.RelationAlgebra

/-- The lemmas of part 42. -/
def lemmas42 : List CycleCode.ChunkLemma :=
  [⟨7, 0o422133040443240240214402420413013140110324110303443130, 0, 1, 4, 1, [0o00500725036,
    0o10300057632, 0o21400075063, 0o30000250637, 0o40000625037, 0o50500712305, 0o61400473561], [0,
    1, 2, 3, 4, 5, 6]⟩,
   ⟨7, 0o143434010312230430144203110124042410230324220404324340, 0, 1, 3, 4, [0o71400071045,
    0o100504713650, 0o110100356071, 0o120100065173, 0o11200016703, 0o131100031670], [0, 1, 2, 3,
    0, 4, 5, 0, 5]⟩,
   ⟨7, 0o443212040424330440442103240441024440410132440202311120, 0, 1, 1, 1, [0o141300467150,
    0o151400270356, 0o20100054276, 0o161000261057, 0o170607312645], [0, 1, 2, 3, 4]⟩,
   ⟨7, 0o422343040434210240143202310241034420410423440203121120, 0, 1, 1, 3, [0o200000315627,
    0o210000065127, 0o220206312750, 0o231004165327, 0o241200001762], [0, 1, 2, 3, 4, 4]⟩,
   ⟨7, 0o311211030444340140322301430342024230240132420401432440, 0, 1, 4, 4, [0o250400475326,
    0o260503741625, 0o270405671032, 0o240200065724, 0o300300007520], [0, 1, 2, 3, 2, 4]⟩,
   ⟨7, 0o431312040234140320434401340444034340220114420302444230, 0, 1, 4, 2, [0o311401675423,
    0o320500765432, 0o330100205671, 0o341500703146], [0, 1, 2, 3, 3]⟩,
   ⟨7, 0o111112010323410130324101230444013240440144440202114420, 0, 1, 1, 3, [0o351000035417,
    0o360607345216, 0o370607254361, 0o360607254316, 0o370607345261, 0o11200045712, 0o70000051347,
    0o400607254361, 0o410607254316, 0o70000041257, 0o400607345261, 0o410607345216], [0, 0, 0, 1,
    2, 3, 4, 5, 5, 6, 6, 6, 7, 8, 9, 9, 9, 10, 11]⟩,
   ⟨7, 0o111131010323140130321401230444013240440311440201444420, 0, 1, 3, 1, [0o351000035407,
    0o360607345206, 0o370607254360, 0o360607254306, 0o370607345260, 0o11200045702, 0o70000050347,
    0o400607254360, 0o410607254306, 0o70000040257, 0o400607345260, 0o410607345206], [0, 0, 0, 1,
    2, 3, 4, 5, 5, 6, 6, 6, 7, 8, 9, 9, 9, 10, 11]⟩]

/-- The networks of the lemmas of part 42 are well formed and occur in no representation. -/
theorem dead42 : ∀ p ∈ lemmas42.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunk _
    (auts := auts)
    (prev :=
      [lemmas1.map (fun l => (l.n, l.code)),
       lemmas2.map (fun l => (l.n, l.code)),
       lemmas4.map (fun l => (l.n, l.code)),
       lemmas5.map (fun l => (l.n, l.code)),
       lemmas7.map (fun l => (l.n, l.code)),
       lemmas8.map (fun l => (l.n, l.code)),
       lemmas10.map (fun l => (l.n, l.code)),
       lemmas15.map (fun l => (l.n, l.code)),
       lemmas19.map (fun l => (l.n, l.code)),
       lemmas20.map (fun l => (l.n, l.code)),
       lemmas21.map (fun l => (l.n, l.code)),
       lemmas23.map (fun l => (l.n, l.code)),
       lemmas24.map (fun l => (l.n, l.code)),
       lemmas25.map (fun l => (l.n, l.code)),
       lemmas26.map (fun l => (l.n, l.code)),
       lemmas27.map (fun l => (l.n, l.code)),
       lemmas28.map (fun l => (l.n, l.code)),
       lemmas37.map (fun l => (l.n, l.code)),
       lemmas39.map (fun l => (l.n, l.code)),
       lemmas40.map (fun l => (l.n, l.code)),
       lemmas41.map (fun l => (l.n, l.code))])
    (refs :=
      [(11, 5), (2, 0), (1, 0), (9, 5), (20, 0), (7, 2), (3, 3), (10, 0), (19, 4), (7, 5), (6, 8),
       (2, 1), (0, 12), (20, 4), (5, 6), (8, 0), (13, 11), (14, 3), (17, 7), (17, 8), (18, 0),
       (20, 5), (15, 10), (19, 8), (4, 0), (12, 19), (7, 1), (20, 6), (16, 6), (14, 0), (19, 13),
       (19, 15), (19, 16), (19, 14)])
    (imports :=
      [(6, 0o224410020314100230444004140330044430200114320),
       (5, 0o244300020442000440210004420400032140), (5, 0o444400040444000440220004420300044230),
       (6, 0o311430030444300140334001430210044320200334120),
       (6, 0o143220010314300430443003140340024430200233420),
       (6, 0o134420010113200310413004140340043130400223440),
       (6, 0o234340020434100340431004340430034340200411320),
       (5, 0o423200040443000240320003430200023220),
       (7, 0o341432030442130440232401420314042330140312110302344430),
       (6, 0o134420010133200310413004340340043130400223440),
       (6, 0o434340040132300310231004320420032340400431240),
       (5, 0o324400030244000220440004440200044420),
       (6, 0o443410040314300430121003110230044220200131320),
       (6, 0o314430030124300110123004210320044230400333240),
       (6, 0o341420030134200410321001330210044220300221130),
       (7, 0o213442020443420140412303440244043120440442440402234440),
       (6, 0o432220040244300320443002440310024430200233120),
       (5, 0o443200040243000420430003440200023320),
       (7, 0o243243020422310440432203240241022320410432440103121110),
       (7, 0o234142020434420340432104340243014320340442430402213440),
       (5, 0o312100030244000120440002440200014420),
       (6, 0o143210010233200420443003340310023430200123120),
       (7, 0o334134030143320310212404420123013110230332220404243340),
       (7, 0o323444030311120230444403140442041440240414420304242430),
       (4, 0o444000040440000440400004440),
       (7, 0o131434010142210310241201420342042430240321420404122440),
       (6, 0o434310040431300340234004320430031340400134340),
       (6, 0o243320020424300440421003240110034210200231120),
       (6, 0o443220040424300440441003240410024440200231120),
       (5, 0o324100030243000220430004440200013320),
       (7, 0o124132010324410230324104230341014230410344440102111110),
       (7, 0o142133010324140430321402230314014230140311110103444410),
       (7, 0o124223010324140230321404230314024230140211110103444410),
       (7, 0o124233010324410230324104230341024230410344440103111110)])
    (CycleCode.dead_cons dead1 <|
      CycleCode.dead_cons dead2 <|
      CycleCode.dead_cons dead4 <|
      CycleCode.dead_cons dead5 <|
      CycleCode.dead_cons dead7 <|
      CycleCode.dead_cons dead8 <|
      CycleCode.dead_cons dead10 <|
      CycleCode.dead_cons dead15 <|
      CycleCode.dead_cons dead19 <|
      CycleCode.dead_cons dead20 <|
      CycleCode.dead_cons dead21 <|
      CycleCode.dead_cons dead23 <|
      CycleCode.dead_cons dead24 <|
      CycleCode.dead_cons dead25 <|
      CycleCode.dead_cons dead26 <|
      CycleCode.dead_cons dead27 <|
      CycleCode.dead_cons dead28 <|
      CycleCode.dead_cons dead37 <|
      CycleCode.dead_cons dead39 <|
      CycleCode.dead_cons dead40 <|
      CycleCode.dead_cons dead41 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S4N0.RA2820
