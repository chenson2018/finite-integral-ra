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
public import Solution.Catalog.Atoms5.S4N0.RA2820.Part8
public import Solution.Catalog.Atoms5.S4N0.RA2820.Part9
public import Solution.Catalog.Atoms5.S4N0.RA2820.Part10

/-!
# The refutation of $2820_{3013}$, part 11
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S4N0.RA2820

open Cslib.RelationAlgebra

/-- The lemmas of part 11. -/
def lemmas11 : List CycleCode.ChunkLemma :=
  [⟨6, 0o322320030442400240342002430420032440300242230, 0, 1, 4, 4, [0o01500634521,
    0o11400465312, 0o21400361425, 0o30400064032], [0, 1, 2, 3, 3]⟩,
   ⟨6, 0o443240040341300430212003420110021110300432130, 0, 1, 4, 1, [0o40200504632,
    0o51300236150, 0o61100030465], [0, 1, 2]⟩,
   ⟨6, 0o443430040322100430431003240110042310200311120, 0, 1, 1, 4, [0o40200513642,
    0o70500624015, 0o61100041365], [0, 1, 2]⟩,
   ⟨6, 0o244220020331100430344004330440021440200214420, 0, 1, 3, 4, [0o101300516302,
    0o10300316520, 0o60200032651, 0o110400364520, 0o121300216345, 0o131300546302, 0o110400264530,
    0o121300316245, 0o131300546203, 0o61200050632, 0o140300036251], [0, 1, 2, 0, 1, 0, 1, 2, 3, 4,
    5, 6, 7, 8, 9, 10, 9]⟩,
   ⟨6, 0o144220010332200430344004330440022440200224420, 0, 1, 3, 4, [0o10300316520,
    0o60200032651, 0o101300516302, 0o110400364025, 0o121300256341, 0o40300356204, 0o110400264035,
    0o121300356241, 0o40300256304, 0o61200050632, 0o140300036251], [0, 1, 2, 0, 1, 2, 0, 3, 4, 5,
    6, 7, 8, 9, 10, 9]⟩,
   ⟨6, 0o143130010243100420424003440420013240300314230, 0, 1, 4, 4, [0o150100243561,
    0o160100354260, 0o170000352406], [0, 1, 2]⟩]

/-- The networks of the lemmas of part 11 are well formed and occur in no representation. -/
theorem dead11 : ∀ p ∈ lemmas11.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunk _
    (auts := auts)
    (prev :=
      [lemmas2.map (fun l => (l.n, l.code)),
       lemmas4.map (fun l => (l.n, l.code)),
       lemmas5.map (fun l => (l.n, l.code)),
       lemmas8.map (fun l => (l.n, l.code)),
       lemmas9.map (fun l => (l.n, l.code)),
       lemmas10.map (fun l => (l.n, l.code))])
    (refs :=
      [(5, 5), (5, 4), (3, 3), (0, 0), (2, 9), (5, 1), (1, 1), (5, 7), (5, 9), (5, 8), (3, 4),
       (5, 2), (4, 0), (2, 4), (5, 6), (2, 8)])
    (imports :=
      [(6, 0o241240020432400440243001320320022430400443240),
       (6, 0o424340040424200240323004230420034240400423240),
       (6, 0o444230040424100440342004230420024440300312230),
       (5, 0o444400040444000440220004420300044230),
       (6, 0o443430040342100430234003420430042340200314320),
       (6, 0o321210030414300240134001110320024330400134240),
       (5, 0o324400030244000220440004440200044420),
       (6, 0o341420030211300420124001110230041220400234340),
       (6, 0o314340030443400140323004430420033240400443240),
       (6, 0o434340040132300310231004320420032340400431240),
       (6, 0o432240040441300340414002440240021120300434430),
       (6, 0o324340030321200230423004240420031240400423240),
       (5, 0o434400040444000340440004440200044420),
       (6, 0o443340040211300420442003140210031420400432140),
       (6, 0o424340040131300210421004340420031240400431240),
       (6, 0o442430040313200430424002140120043210400324240)])
    (CycleCode.dead_cons dead2 <|
      CycleCode.dead_cons dead4 <|
      CycleCode.dead_cons dead5 <|
      CycleCode.dead_cons dead8 <|
      CycleCode.dead_cons dead9 <|
      CycleCode.dead_cons dead10 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S4N0.RA2820
