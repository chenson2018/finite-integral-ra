/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S4N0.RA2820.Base
public import Solution.Catalog.Atoms5.S4N0.RA2820.Part2
public import Solution.Catalog.Atoms5.S4N0.RA2820.Part4
public import Solution.Catalog.Atoms5.S4N0.RA2820.Part5
public import Solution.Catalog.Atoms5.S4N0.RA2820.Part17
public import Solution.Catalog.Atoms5.S4N0.RA2820.Part18
public import Solution.Catalog.Atoms5.S4N0.RA2820.Part23
public import Solution.Catalog.Atoms5.S4N0.RA2820.Part24
public import Solution.Catalog.Atoms5.S4N0.RA2820.Part25
public import Solution.Catalog.Atoms5.S4N0.RA2820.Part26
public import Solution.Catalog.Atoms5.S4N0.RA2820.Part27

/-!
# The refutation of $2820_{3013}$, part 28
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S4N0.RA2820

open Cslib.RelationAlgebra

/-- The lemmas of part 28. -/
def lemmas28 : List CycleCode.ChunkLemma :=
  [⟨6, 0o324430030424300240444004240440044440200334420, 0, 1, 4, 1, [0o00100243561,
    0o10000231546, 0o00100352461, 0o10000321456], [0, 1, 2, 3]⟩,
   ⟨6, 0o442220040433300440444002340330023430200234320, 0, 1, 3, 4, [0o20400061253,
    0o30000020536, 0o40300006532], [0, 1, 2]⟩,
   ⟨6, 0o334340030313400330424004140120033210400444240, 0, 1, 4, 4, [0o50200320654,
    0o61202130654, 0o71400060531, 0o71400060431], [0, 1, 2, 3, 2]⟩,
   ⟨6, 0o112310010221400120244002220440031440200144420, 0, 1, 3, 4, [0o100500631052,
    0o110500613052], [0, 1, 0]⟩,
   ⟨6, 0o213320020244300120441003440210034420200231120, 0, 1, 4, 4, [0o120606521304,
    0o130000034216, 0o141500623140], [0, 1, 2]⟩,
   ⟨6, 0o311240030424100140421001240420024240300411230, 0, 1, 4, 4, [0o130000024316,
    0o150403164025], [0, 0, 1]⟩,
   ⟨6, 0o443220040424300440441003240410024440200231120, 0, 1, 4, 4, [0o160606531204,
    0o170100524061, 0o10606143250], [0, 1, 2]⟩,
   ⟨6, 0o432330040234200320131002310230034320300321330, 0, 1, 4, 4, [0o200000234016,
    0o210203042651], [0, 0, 0, 1]⟩,
   ⟨6, 0o241340020321300430313001230120031110200433220, 0, 1, 4, 1, [0o220100254160,
    0o230200154620, 0o240300246351, 0o250300026345, 0o131100003562], [0, 1, 2, 3, 4]⟩]

/-- The networks of the lemmas of part 28 are well formed and occur in no representation. -/
theorem dead28 : ∀ p ∈ lemmas28.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunk _
    (auts := auts)
    (prev :=
      [lemmas2.map (fun l => (l.n, l.code)),
       lemmas4.map (fun l => (l.n, l.code)),
       lemmas5.map (fun l => (l.n, l.code)),
       lemmas17.map (fun l => (l.n, l.code)),
       lemmas18.map (fun l => (l.n, l.code)),
       lemmas23.map (fun l => (l.n, l.code)),
       lemmas24.map (fun l => (l.n, l.code)),
       lemmas25.map (fun l => (l.n, l.code)),
       lemmas26.map (fun l => (l.n, l.code)),
       lemmas27.map (fun l => (l.n, l.code))])
    (refs :=
      [(9, 0), (6, 0), (5, 6), (8, 0), (8, 1), (7, 4), (9, 1), (0, 0), (5, 17), (7, 10), (9, 3),
       (1, 0), (2, 3), (9, 4), (9, 7), (3, 0), (2, 11), (9, 11), (2, 29), (7, 15), (9, 13),
       (4, 0)])
    (imports :=
      [(7, 0o434342040244240320431404440234034320140421310102444410),
       (7, 0o442334040444220440424302440441034240310324430204231120),
       (6, 0o323240030411200240324003130240021220400424440),
       (5, 0o324100030243000220430004440200013320), (5, 0o324300030342000230420004440400032240),
       (6, 0o443330040214100420444003140220034420300314230),
       (7, 0o143241010344220430442203440444024440330422430201224320),
       (5, 0o444400040444000440220004420300044230),
       (6, 0o243220020441200440234003420140021310200224420),
       (6, 0o423120040423400240412003240140013110200242420),
       (7, 0o114242010331220130241404320424021440120421210302244230),
       (5, 0o244300020442000440210004420400032140),
       (6, 0o234340020434100340431004340430034340200411320),
       (7, 0o214141020443420140343304430123013410240443220101233410),
       (7, 0o134242010423240340441404240424023440120421210302444230),
       (6, 0o342420030212400420324002130420042240400244240),
       (6, 0o133210010213200320243003120340023430400123440),
       (7, 0o121133010234330220344401330422014440440334240303342430),
       (6, 0o121320010233400220123001310120033210400243240),
       (6, 0o311120030231400120423001340340011230200243420),
       (7, 0o234342020233110320432104340241033320410412440302111130),
       (5, 0o432100040243000320340002430200013420)])
    (CycleCode.dead_cons dead2 <|
      CycleCode.dead_cons dead4 <|
      CycleCode.dead_cons dead5 <|
      CycleCode.dead_cons dead17 <|
      CycleCode.dead_cons dead18 <|
      CycleCode.dead_cons dead23 <|
      CycleCode.dead_cons dead24 <|
      CycleCode.dead_cons dead25 <|
      CycleCode.dead_cons dead26 <|
      CycleCode.dead_cons dead27 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S4N0.RA2820
