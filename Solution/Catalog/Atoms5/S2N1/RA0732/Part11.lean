/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S2N1.RA0732.Base
public import Solution.Catalog.Atoms5.S2N1.RA0732.Part2
public import Solution.Catalog.Atoms5.S2N1.RA0732.Part3
public import Solution.Catalog.Atoms5.S2N1.RA0732.Part7
public import Solution.Catalog.Atoms5.S2N1.RA0732.Part8
public import Solution.Catalog.Atoms5.S2N1.RA0732.Part9
public import Solution.Catalog.Atoms5.S2N1.RA0732.Part10

/-!
# The refutation of $732_{1316}$, part 11
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S2N1.RA732

open Cslib.RelationAlgebra

/-- The lemmas of part 11. -/
def lemmas11 : List CycleCode.ChunkLemma :=
  [⟨6, 0o322430040414400230412002130210033120400432130, 0, 1, 2, 2, [0o00200001625,
    0o10200425631, 0o20400065341, 0o00100000361, 0o00300006412], [0, 1, 0, 2, 0, 3, 0, 3, 4, 4, 3,
    3]⟩,
   ⟨6, 0o134320010223400420332003240310044440400232130, 0, 1, 2, 2, [0o00200000634,
    0o30200134620], [0, 1]⟩,
   ⟨6, 0o134230010323200440424003230240024220200423320, 0, 1, 4, 3, [0o40000010346,
    0o50400060512, 0o60400061054, 0o60400060145, 0o70200102634, 0o100500601234, 0o110000052416,
    0o120300026015, 0o130400061435, 0o140400065120], [0, 1, 2, 3, 1, 4, 1, 4, 5, 1, 0, 6, 7, 8, 3,
    7, 6, 7, 9, 3]⟩,
   ⟨6, 0o231420020314400440241001120210033320100231110, 0, 1, 4, 2, [0o150400060514,
    0o00200001623], [0, 1, 1, 1, 1, 1, 0]⟩,
   ⟨6, 0o442440030414200330112002110210033120300322140, 0, 1, 2, 2, [0o60300036542,
    0o00200001625, 0o00100001260], [0, 1, 2, 2]⟩,
   ⟨6, 0o244440020211100320333003140220031420400314230, 0, 1, 2, 1, [0o00200000621,
    0o110200010623, 0o00200003645], [0, 0, 0, 0, 1, 1, 1, 2]⟩,
   ⟨6, 0o242440020441200330243002320410031330400324130, 0, 1, 2, 2, [0o00200000645,
    0o00100000461, 0o50200012654], [0, 1, 1, 0, 2, 1, 1, 1, 1, 1, 1]⟩]

/-- The networks of the lemmas of part 11 are well formed and occur in no representation. -/
theorem dead11 : ∀ p ∈ lemmas11.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunk _
    (auts := auts)
    (prev :=
      [lemmas2.map (fun l => (l.n, l.code)),
       lemmas3.map (fun l => (l.n, l.code)),
       lemmas7.map (fun l => (l.n, l.code)),
       lemmas8.map (fun l => (l.n, l.code)),
       lemmas9.map (fun l => (l.n, l.code)),
       lemmas10.map (fun l => (l.n, l.code))])
    (refs :=
      [(5, 0), (3, 8), (4, 4), (3, 9), (4, 6), (2, 1), (4, 5), (0, 7), (1, 1), (2, 2), (4, 7),
       (2, 0), (4, 8), (4, 9)])
    (imports :=
      [(4, 0o223000020410000230200004120), (6, 0o142440010233200320224002420420034230100323210),
       (5, 0o243200020234000320310004440400023130),
       (6, 0o442440030233200320224002420420034230100323210),
       (5, 0o224400020324000240410003230100033110), (5, 0o323100040423000230240004220200014320),
       (5, 0o333100040224000420420004230100013210),
       (6, 0o224240020343200240132003310310024440400322130),
       (6, 0o331330040233200420224001420320044240400423230),
       (5, 0o412400030224000120310002240400033130), (5, 0o442300030331000340240002420200041320),
       (5, 0o321300040422000230310001240400042130), (5, 0o333300040243000420220004320400044230),
       (5, 0o312100040213000120420002130300014240)])
    (CycleCode.dead_cons dead2 <|
      CycleCode.dead_cons dead3 <|
      CycleCode.dead_cons dead7 <|
      CycleCode.dead_cons dead8 <|
      CycleCode.dead_cons dead9 <|
      CycleCode.dead_cons dead10 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S2N1.RA732
