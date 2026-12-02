/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S4N0.RA2820.Base
public import Solution.Catalog.Atoms5.S4N0.RA2820.Part4
public import Solution.Catalog.Atoms5.S4N0.RA2820.Part17
public import Solution.Catalog.Atoms5.S4N0.RA2820.Part18
public import Solution.Catalog.Atoms5.S4N0.RA2820.Part26
public import Solution.Catalog.Atoms5.S4N0.RA2820.Part27
public import Solution.Catalog.Atoms5.S4N0.RA2820.Part28
public import Solution.Catalog.Atoms5.S4N0.RA2820.Part29
public import Solution.Catalog.Atoms5.S4N0.RA2820.Part39
public import Solution.Catalog.Atoms5.S4N0.RA2820.Part40
public import Solution.Catalog.Atoms5.S4N0.RA2820.Part44
public import Solution.Catalog.Atoms5.S4N0.RA2820.Part51
public import Solution.Catalog.Atoms5.S4N0.RA2820.Part52
public import Solution.Catalog.Atoms5.S4N0.RA2820.Part53
public import Solution.Catalog.Atoms5.S4N0.RA2820.Part54

/-!
# The refutation of $2820_{3013}$, part 55
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S4N0.RA2820

open Cslib.RelationAlgebra

/-- The lemmas of part 55. -/
def lemmas55 : List CycleCode.ChunkLemma :=
  [⟨6, 0o112410010441400140434002440120041310200144220, 0, 1, 4, 4, [0o00005423106,
    0o10105413260, 0o20606103452, 0o30005210346], [0, 1, 2, 3]⟩,
   ⟨6, 0o244320020444300440421004440410034240200231120, 0, 1, 4, 4, [0o40001342056,
    0o50100045260, 0o60005204316], [0, 1, 2]⟩,
   ⟨6, 0o233140020341400330214003420240011120300444430, 0, 1, 4, 4, [0o70200052603,
    0o70200035604, 0o100202403651, 0o111400064503, 0o120300056321, 0o111400065403], [0, 1, 2, 3,
    4, 5]⟩,
   ⟨6, 0o423240040421400240314003230140021110300444430, 0, 1, 2, 1, [0o130300056103,
    0o140501642035, 0o150200010653], [0, 1, 2, 2]⟩,
   ⟨6, 0o143210010213400420243003120430023440400143340, 0, 1, 4, 4, [0o160606140352,
    0o130400065412], [0, 1]⟩,
   ⟨6, 0o413430040222100120331003230210042320100311110, 0, 1, 1, 4, [0o171100045362,
    0o200100134562, 0o210606513204, 0o221300036425, 0o50100014563], [0, 1, 2, 3, 4]⟩,
   ⟨6, 0o432410040444100340443002440310044430200113120, 0, 1, 4, 4, [0o230500615423,
    0o241500654312], [0, 1]⟩]

/-- The networks of the lemmas of part 55 are well formed and occur in no representation. -/
theorem dead55 : ∀ p ∈ lemmas55.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunk _
    (auts := auts)
    (prev :=
      [lemmas4.map (fun l => (l.n, l.code)),
       lemmas17.map (fun l => (l.n, l.code)),
       lemmas18.map (fun l => (l.n, l.code)),
       lemmas26.map (fun l => (l.n, l.code)),
       lemmas27.map (fun l => (l.n, l.code)),
       lemmas28.map (fun l => (l.n, l.code)),
       lemmas29.map (fun l => (l.n, l.code)),
       lemmas39.map (fun l => (l.n, l.code)),
       lemmas40.map (fun l => (l.n, l.code)),
       lemmas44.map (fun l => (l.n, l.code)),
       lemmas51.map (fun l => (l.n, l.code)),
       lemmas52.map (fun l => (l.n, l.code)),
       lemmas53.map (fun l => (l.n, l.code)),
       lemmas54.map (fun l => (l.n, l.code))])
    (refs :=
      [(13, 0), (13, 1), (10, 3), (9, 2), (8, 7), (0, 0), (13, 2), (3, 1), (13, 4), (6, 0),
       (11, 2), (12, 0), (13, 5), (7, 0), (13, 7), (1, 12), (13, 8), (4, 12), (2, 0), (13, 9),
       (5, 0)])
    (imports :=
      [(7, 0o121412010441430240412101440342041130240142420402312440),
       (7, 0o141231010144340410314201430424024140120334210401424240),
       (7, 0o444223040231410420441204340414021440140241110203124420),
       (7, 0o241113020124430410231401220444014340440141440203344420),
       (7, 0o244234020441430440432404440142021310240342420104342410),
       (5, 0o244300020442000440210004420400032140),
       (7, 0o422431040144430210312402430442044140210342420401342140),
       (5, 0o324300030342000230420004440400032240),
       (7, 0o442332040432210440444302340331032430240324320102131410),
       (5, 0o324200030342000230420004440400022240),
       (6, 0o444430040233100420344004330210043420200314120),
       (5, 0o324200030123000210310004230400023140),
       (7, 0o111312010342410130244401420433032440440144340202143420),
       (5, 0o312100030244000120440002440200014420),
       (7, 0o424212040344240230421104440313024230420121140302413230),
       (6, 0o121110010432300240132001310320012330200132220),
       (7, 0o111311010324420130212301220432034140230142320401232340),
       (7, 0o442413040413340440321202130312043230120131110103422210),
       (5, 0o432100040243000320340002430200013420),
       (7, 0o421113040423120240443401240423013440440113240403243440),
       (6, 0o324430030424300240444004240440044440200334420)])
    (CycleCode.dead_cons dead4 <|
      CycleCode.dead_cons dead17 <|
      CycleCode.dead_cons dead18 <|
      CycleCode.dead_cons dead26 <|
      CycleCode.dead_cons dead27 <|
      CycleCode.dead_cons dead28 <|
      CycleCode.dead_cons dead29 <|
      CycleCode.dead_cons dead39 <|
      CycleCode.dead_cons dead40 <|
      CycleCode.dead_cons dead44 <|
      CycleCode.dead_cons dead51 <|
      CycleCode.dead_cons dead52 <|
      CycleCode.dead_cons dead53 <|
      CycleCode.dead_cons dead54 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S4N0.RA2820
