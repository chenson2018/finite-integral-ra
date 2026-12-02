/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S4N0.RA2820.Base
public import Solution.Catalog.Atoms5.S4N0.RA2820.Part1
public import Solution.Catalog.Atoms5.S4N0.RA2820.Part2
public import Solution.Catalog.Atoms5.S4N0.RA2820.Part3
public import Solution.Catalog.Atoms5.S4N0.RA2820.Part4
public import Solution.Catalog.Atoms5.S4N0.RA2820.Part5
public import Solution.Catalog.Atoms5.S4N0.RA2820.Part7

/-!
# The refutation of $2820_{3013}$, part 8
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S4N0.RA2820

open Cslib.RelationAlgebra

/-- The lemmas of part 8. -/
def lemmas8 : List CycleCode.ChunkLemma :=
  [⟨6, 0o244430020113200410442004140210043420400322140, 0, 1, 4, 4, [0o01500635014,
    0o10300006531], [0, 1]⟩,
   ⟨6, 0o134220010432200340244004320440022440200224420, 0, 1, 3, 4, [0o20400360425,
    0o31300356124, 0o20400260534, 0o40100325461, 0o50200240635, 0o31300246135, 0o50200350624], [0,
    1, 2, 3, 4, 5, 6]⟩,
   ⟨6, 0o213110020434400140444003340440014440200144420, 0, 1, 3, 4, [0o60200031642,
    0o10300006431, 0o70500613042, 0o10300006321], [0, 0, 0, 1, 1, 2, 3, 3, 1]⟩,
   ⟨6, 0o444230040424100440342004230420024440300312230, 0, 1, 4, 4, [0o100000024516,
    0o110400062451, 0o71300436251], [0, 1, 2]⟩,
   ⟨6, 0o432240040441300340414002440240021120300434430, 0, 1, 4, 4, [0o101000035406,
    0o30500643051], [0, 1]⟩,
   ⟨6, 0o443240040214300420132003110320024330400432240, 0, 1, 4, 4, [0o121500641520,
    0o60400065340], [0, 1]⟩,
   ⟨6, 0o341420030134200410321001330210044220300221130, 0, 1, 1, 4, [0o131100340261,
    0o140500652041, 0o150500640215, 0o100100031562, 0o160200204651], [0, 1, 2, 3, 4]⟩,
   ⟨6, 0o412420040212400120113002110310042130400243140, 0, 1, 4, 4, [0o120300156430,
    0o120300046521], [0, 1]⟩,
   ⟨6, 0o214340020241400120123004410120031210200443220, 0, 1, 4, 4, [0o100000045206,
    0o31500624051], [0, 1]⟩,
   ⟨6, 0o234340020112300310421004140420032240400431240, 0, 1, 4, 4, [0o101200015623,
    0o120500621540], [0, 1]⟩,
   ⟨6, 0o241430020323100430231001220310043330200311120, 0, 1, 1, 4, [0o130100250461,
    0o101100031562], [0, 1]⟩]

/-- The networks of the lemmas of part 8 are well formed and occur in no representation. -/
theorem dead8 : ∀ p ∈ lemmas8.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunk _
    (auts := auts)
    (prev :=
      [lemmas1.map (fun l => (l.n, l.code)),
       lemmas2.map (fun l => (l.n, l.code)),
       lemmas3.map (fun l => (l.n, l.code)),
       lemmas4.map (fun l => (l.n, l.code)),
       lemmas5.map (fun l => (l.n, l.code)),
       lemmas7.map (fun l => (l.n, l.code))])
    (refs :=
      [(0, 2), (5, 0), (4, 0), (4, 3), (0, 3), (2, 3), (1, 0), (4, 5), (3, 0), (3, 1), (4, 7),
       (4, 17), (2, 1), (4, 16), (4, 15)])
    (imports :=
      [(6, 0o434410040434100340243004320430044440200113320), (4, 0o444000040440000440400004440),
       (6, 0o244230020312300430242004120310022430400332140),
       (6, 0o234340020434100340431004340430034340200411320),
       (6, 0o234240020432400340132004310320022330400442240),
       (6, 0o342240030234100420342002330240024420300412430),
       (5, 0o444400040444000440220004420300044230),
       (6, 0o423440040424400240444003240440044440300444430),
       (5, 0o244300020442000440210004420400032140), (5, 0o324400030244000220440004440200044420),
       (6, 0o442140040441200440324002430240011220300424430),
       (6, 0o112230010323400130112002210230023120400342340),
       (6, 0o431240040123400310132001210230023320400442340),
       (6, 0o313420030234300120132003310210044320400232140),
       (6, 0o134120010212300320234004120340012330400234440)])
    (CycleCode.dead_cons dead1 <|
      CycleCode.dead_cons dead2 <|
      CycleCode.dead_cons dead3 <|
      CycleCode.dead_cons dead4 <|
      CycleCode.dead_cons dead5 <|
      CycleCode.dead_cons dead7 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S4N0.RA2820
