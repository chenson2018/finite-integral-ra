/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S4N0.RA1891.Base
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part980
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1206
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1371
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1528
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1561
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1591
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1924
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1925
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1943
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2035
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2092
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2125
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2193
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2319
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2325
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2345
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2349
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2364
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2375
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2378
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2388
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2398
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2504
public import Solution.Theory.Chunks9

/-!
# The refutation of $1891_{3013}$, part 2507
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S4N0.RA1891

open Cslib.RelationAlgebra

/-- The lemmas of part 2507. -/
def lemmas2507 : List CycleCode.ChunkLemma :=
  [⟨8, 0o234114320314343330141344110443114440333131430424433340433413240, 0, 1, 2, 2,
    [0x00110574683, 0x11608615437, 0x20037064518, 0x31145037681, 0x41261504873, 0x50175346081,
    0x60070463518, 0x71047065218, 0x81783710564, 0x90786341570, 0xa0781367504, 0xb0156714380,
    0xc1786713504, 0xd0375638104, 0xe1785173604, 0xf0435786104], [0, 1, 2, 3, 4, 5, 0, 6, 7, 1, 2,
    8, 3, 9, 10, 11, 12, 13, 4, 14, 5, 6, 1, 15]⟩,
   ⟨8, 0o432434440411313340144132110414441440133334110344114330143343410, 0, 1, 4, 2,
    [0x101145201783, 0x111374258301, 0x120051720438, 0x130530842715, 0x141340378215,
    0x151060512378, 0x160357248310, 0x171312608735, 0x181054120378, 0x191123064587], [0, 1, 2, 3,
    4, 5, 6, 7, 8, 5, 9]⟩]

/-- The networks of the lemmas of part 2507 are well formed and occur in no representation. -/
theorem dead2507 : ∀ p ∈ lemmas2507.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunkW _
    (auts := auts)
    (prev :=
      [lemmas980.map (fun l => (l.n, l.code)),
       lemmas1206.map (fun l => (l.n, l.code)),
       lemmas1371.map (fun l => (l.n, l.code)),
       lemmas1528.map (fun l => (l.n, l.code)),
       lemmas1561.map (fun l => (l.n, l.code)),
       lemmas1591.map (fun l => (l.n, l.code)),
       lemmas1924.map (fun l => (l.n, l.code)),
       lemmas1925.map (fun l => (l.n, l.code)),
       lemmas1943.map (fun l => (l.n, l.code)),
       lemmas2035.map (fun l => (l.n, l.code)),
       lemmas2092.map (fun l => (l.n, l.code)),
       lemmas2125.map (fun l => (l.n, l.code)),
       lemmas2193.map (fun l => (l.n, l.code)),
       lemmas2319.map (fun l => (l.n, l.code)),
       lemmas2325.map (fun l => (l.n, l.code)),
       lemmas2345.map (fun l => (l.n, l.code)),
       lemmas2349.map (fun l => (l.n, l.code)),
       lemmas2364.map (fun l => (l.n, l.code)),
       lemmas2375.map (fun l => (l.n, l.code)),
       lemmas2378.map (fun l => (l.n, l.code)),
       lemmas2388.map (fun l => (l.n, l.code)),
       lemmas2398.map (fun l => (l.n, l.code)),
       lemmas2504.map (fun l => (l.n, l.code))])
    (refs :=
      [(20, 21), (9, 29), (2, 17), (17, 17), (9, 30), (5, 14), (21, 29), (0, 5), (3, 20),
       (16, 17), (14, 11), (22, 12), (13, 18), (18, 28), (19, 20), (8, 20), (4, 17), (15, 15),
       (11, 17), (7, 0), (6, 31), (10, 17), (15, 17), (22, 16), (1, 8), (12, 18)])
    (imports :=
      [(8, 0o434342340431323340313244330422131140114433210242222120133414410),
       (8, 0o243314420122212410341323230444332440134121410334134330142234310),
       (8, 0o134443110324342330314424230134244110132434310323444330212222220),
       (8, 0o113311410334424130444233340132434410223144320231222220244343320),
       (8, 0o344112330434234440312434330124414110233122220222344320134343210),
       (8, 0o314232430413423140443234140112323410324343130242222220243334420),
       (8, 0o342134230133442410141322310434113440431341340314434330222211120),
       (8, 0o311134230424132140432321240443214340141312410324333430222221220),
       (8, 0o212222120144333110344232430343424430341234430412323440113341110),
       (8, 0o122211210414323240434132140314124330344134130341214430323314430),
       (8, 0o221212220344343230414341440233124120334134330412433340123414110),
       (8, 0o333141430241423320441133440332411430421441340231212220243341320),
       (8, 0o222212220233441220314432330443423140343144430312443430121343110),
       (8, 0o321143430342341230414311440233412120222434320433433240141142310),
       (8, 0o221222220443431240343341430124323410343243230412334440121433110),
       (8, 0o413433440313341130124343110122343210431334240433432340141431310),
       (8, 0o113321310341433130344213430133431410324244330131323210133144310),
       (8, 0o244133320112333410321344130134112210132331310443334340133412410),
       (8, 0o134314410431432340342414330411231440434142140424341340142124210),
       (8, 0o334143430444413340121244410124114210334441230433124340143414310),
       (8, 0o332113130433314340311432330143413110424131440433143240114344310),
       (8, 0o431413340413433340133441110443243340144143410313343430233424120),
       (8, 0o341141330321444430131341210244411320124441410331434230134444310),
       (8, 0o411234140434413140433131340334424330211343320344114130313341430),
       (8, 0o113434410313322130414323140314443130433334140314234330142243110),
       (8, 0o134134410413343340434334140133313310112334310444433140143332410)])
    (CycleCode.dead_cons dead980 <|
      CycleCode.dead_cons dead1206 <|
      CycleCode.dead_cons dead1371 <|
      CycleCode.dead_cons dead1528 <|
      CycleCode.dead_cons dead1561 <|
      CycleCode.dead_cons dead1591 <|
      CycleCode.dead_cons dead1924 <|
      CycleCode.dead_cons dead1925 <|
      CycleCode.dead_cons dead1943 <|
      CycleCode.dead_cons dead2035 <|
      CycleCode.dead_cons dead2092 <|
      CycleCode.dead_cons dead2125 <|
      CycleCode.dead_cons dead2193 <|
      CycleCode.dead_cons dead2319 <|
      CycleCode.dead_cons dead2325 <|
      CycleCode.dead_cons dead2345 <|
      CycleCode.dead_cons dead2349 <|
      CycleCode.dead_cons dead2364 <|
      CycleCode.dead_cons dead2375 <|
      CycleCode.dead_cons dead2378 <|
      CycleCode.dead_cons dead2388 <|
      CycleCode.dead_cons dead2398 <|
      CycleCode.dead_cons dead2504 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S4N0.RA1891
