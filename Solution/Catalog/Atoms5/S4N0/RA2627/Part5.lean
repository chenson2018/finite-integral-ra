/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S4N0.RA2627.Base
public import Solution.Catalog.Atoms5.S4N0.RA2627.Part0
public import Solution.Catalog.Atoms5.S4N0.RA2627.Part1
public import Solution.Catalog.Atoms5.S4N0.RA2627.Part2
public import Solution.Catalog.Atoms5.S4N0.RA2627.Part3
public import Solution.Catalog.Atoms5.S4N0.RA2627.Part4

/-!
# The refutation of $2627_{3013}$, part 5
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S4N0.RA2627

open Cslib.RelationAlgebra

/-- The lemmas of part 5. -/
def lemmas5 : List CycleCode.ChunkLemma :=
  [⟨6, 0o413310040444200140211003420340034130100121410, 0, 1, 4, 4, [0o00300006431,
    0o11300056140, 0o20100054162], [0, 0, 1, 2]⟩,
   ⟨6, 0o432340040244300320131002410110034310100431110, 0, 1, 2, 4, [0o00100005164,
    0o00300006421], [0, 0, 0, 1, 1]⟩,
   ⟨6, 0o211210020332400130341001330410022440400141140, 0, 1, 4, 3, [0o00300006130,
    0o00300006120], [0, 0, 1, 1, 0, 0]⟩,
   ⟨6, 0o231210020332400330341001330410022440400141140, 0, 1, 4, 3, [0o00300006130,
    0o00300006120], [0, 1, 1, 0]⟩,
   ⟨6, 0o332140030312100330341002130410012440400411140, 0, 1, 4, 3, [0o00300006130,
    0o00300006120], [0, 1, 1, 1, 0]⟩,
   ⟨6, 0o424340040124300210334004230110034310100434110, 0, 1, 4, 2, [0o00100004065,
    0o00300006520], [0, 1]⟩,
   ⟨6, 0o421310040134300210443001340210034420400133140, 0, 1, 4, 1, [0o00100003061,
    0o00100004061], [0, 0, 1]⟩,
   ⟨6, 0o424340040424300240334004230110034310100434110, 0, 1, 4, 2, [0o00100004063,
    0o00100004065], [0, 1, 0, 0]⟩,
   ⟨6, 0o433210040113400310134003110420023340400144240, 0, 1, 1, 4, [0o00100004160,
    0o00100003160], [0, 0, 1, 0]⟩,
   ⟨6, 0o331220030341300330413001440410021140200233120, 0, 1, 4, 4, [0o30100043162,
    0o00300006241, 0o00300006231], [0, 0, 1, 1, 2, 2, 1, 1]⟩,
   ⟨6, 0o133340010223400320231003220310033330400441140, 0, 1, 1, 4, [0o00100004160,
    0o00100005160], [0, 0, 1]⟩,
   ⟨6, 0o332210030333400330334002330210023320400144140, 0, 1, 1, 4, [0o00100004160,
    0o00100003160], [0, 1, 0]⟩,
   ⟨6, 0o244210020412100440243004120430022440400113340, 0, 1, 4, 1, [0o40100352461,
    0o50200432651, 0o60200432651, 0o70100352461, 0o00100002061], [0, 1, 2, 3, 4]⟩,
   ⟨6, 0o424440040123300210344004230110043410100434110, 0, 1, 2, 4, [0o00100004165,
    0o00300006521], [0, 1]⟩,
   ⟨6, 0o424340040124300210344004230110034410100434110, 0, 1, 4, 2, [0o00100004065,
    0o00300006520], [0, 1]⟩]

/-- The networks of the lemmas of part 5 are well formed and occur in no representation. -/
theorem dead5 : ∀ p ∈ lemmas5.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunk _
    (auts := auts)
    (prev :=
      [lemmas0.map (fun l => (l.n, l.code)),
       lemmas1.map (fun l => (l.n, l.code)),
       lemmas2.map (fun l => (l.n, l.code)),
       lemmas3.map (fun l => (l.n, l.code)),
       lemmas4.map (fun l => (l.n, l.code))])
    (refs :=
      [(4, 1), (1, 0), (1, 5), (3, 7), (0, 17), (2, 15), (2, 16), (0, 14)])
    (imports :=
      [(4, 0o344000030440000440100004410), (5, 0o414300040434000140430004340200034320),
       (5, 0o434300040434000340430004340200034320), (5, 0o314400030144000110440004440200044420),
       (6, 0o424240040423200240124004210320023230100424210),
       (6, 0o413220040224400120244003220410024440200244120),
       (6, 0o414220040224400120244004220310024430200244120),
       (6, 0o424240040424200240124004210420024240100424210)])
    (CycleCode.dead_cons dead0 <|
      CycleCode.dead_cons dead1 <|
      CycleCode.dead_cons dead2 <|
      CycleCode.dead_cons dead3 <|
      CycleCode.dead_cons dead4 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S4N0.RA2627
