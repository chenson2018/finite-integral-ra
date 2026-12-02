/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S4N0.RA2820.Base
public import Solution.Catalog.Atoms5.S4N0.RA2820.Part4
public import Solution.Catalog.Atoms5.S4N0.RA2820.Part5
public import Solution.Catalog.Atoms5.S4N0.RA2820.Part7
public import Solution.Catalog.Atoms5.S4N0.RA2820.Part14
public import Solution.Catalog.Atoms5.S4N0.RA2820.Part20
public import Solution.Catalog.Atoms5.S4N0.RA2820.Part22
public import Solution.Catalog.Atoms5.S4N0.RA2820.Part24
public import Solution.Catalog.Atoms5.S4N0.RA2820.Part30
public import Solution.Catalog.Atoms5.S4N0.RA2820.Part33
public import Solution.Catalog.Atoms5.S4N0.RA2820.Part34

/-!
# The refutation of $2820_{3013}$, part 35
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S4N0.RA2820

open Cslib.RelationAlgebra

/-- The lemmas of part 35. -/
def lemmas35 : List CycleCode.ChunkLemma :=
  [⟨7, 0o124341010423220240344404230422033440440424240301242430, 0, 1, 4, 2, [0o00501726453,
    0o10000354167], [0, 1]⟩,
   ⟨7, 0o424422040123440210441304240431043440110241310302431130, 0, 1, 1, 4, [0o20100506271,
    0o31500756013, 0o40200016750, 0o50005230647, 0o61500753264], [0, 1, 2, 3, 4]⟩,
   ⟨7, 0o441123040423410440324101230444013240440244440303114430, 0, 1, 2, 4, [0o61500724516,
    0o61500735416, 0o70300007321], [0, 1, 2]⟩,
   ⟨7, 0o244113020444430440323204430324014230420143240403324240, 0, 1, 4, 4, [0o100607246503,
    0o110103426570, 0o121502716504, 0o131100504672], [0, 1, 2, 3]⟩,
   ⟨7, 0o324242030324410230324104230341024230410444440302111130, 0, 1, 1, 2, [0o140300217360],
    [0]⟩,
   ⟨7, 0o424443040142310210141204410342042430240431420403122440, 0, 1, 4, 4, [0o150504716305],
    [0]⟩,
   ⟨7, 0o124342010121230210134204210423031340440424240402323440, 0, 1, 4, 3, [0o160406374105,
    0o171100361472, 0o41200062714, 0o201100064271, 0o41200042716], [0, 1, 2, 3, 4, 3]⟩]

/-- The networks of the lemmas of part 35 are well formed and occur in no representation. -/
theorem dead35 : ∀ p ∈ lemmas35.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunk _
    (auts := auts)
    (prev :=
      [lemmas4.map (fun l => (l.n, l.code)),
       lemmas5.map (fun l => (l.n, l.code)),
       lemmas7.map (fun l => (l.n, l.code)),
       lemmas14.map (fun l => (l.n, l.code)),
       lemmas20.map (fun l => (l.n, l.code)),
       lemmas22.map (fun l => (l.n, l.code)),
       lemmas24.map (fun l => (l.n, l.code)),
       lemmas30.map (fun l => (l.n, l.code)),
       lemmas33.map (fun l => (l.n, l.code)),
       lemmas34.map (fun l => (l.n, l.code))])
    (refs :=
      [(8, 0), (5, 8), (1, 4), (4, 5), (0, 0), (8, 3), (9, 1), (2, 0), (8, 5), (7, 6), (6, 13),
       (4, 12), (9, 2), (8, 8), (3, 68), (9, 4), (0, 1)])
    (imports :=
      [(7, 0o244422020314310430343404130214044420430233140202144320),
       (7, 0o224314020232410220421304340424032240420141240304134230),
       (6, 0o443340040211300420442003140210031420400432140),
       (6, 0o311430030444300140334001430210044320200334120),
       (5, 0o244300020442000440210004420400032140),
       (7, 0o324413030414430240144204110231044420210144320103321110),
       (6, 0o232410020324100330444002240440044440300114430), (4, 0o444000040440000440400004440),
       (7, 0o311243030214230120442301140234024420340422330403334440),
       (7, 0o334434030244120320143204410223044420230313220404223340),
       (7, 0o441433040433410440144201310324043430240344220303124430),
       (6, 0o243340020324300430443003240310034430400433140),
       (6, 0o443210040244300420441003440410024440200131120),
       (7, 0o112121010443420140444302440434013440240244320101234410),
       (7, 0o412421040112320110434202140421042340420234240301221230),
       (6, 0o431340040431200340424001340120031210400424240),
       (5, 0o324400030244000220440004440200044420)])
    (CycleCode.dead_cons dead4 <|
      CycleCode.dead_cons dead5 <|
      CycleCode.dead_cons dead7 <|
      CycleCode.dead_cons dead14 <|
      CycleCode.dead_cons dead20 <|
      CycleCode.dead_cons dead22 <|
      CycleCode.dead_cons dead24 <|
      CycleCode.dead_cons dead30 <|
      CycleCode.dead_cons dead33 <|
      CycleCode.dead_cons dead34 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S4N0.RA2820
