/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S2N1.RA0732.Base
public import Solution.Catalog.Atoms5.S2N1.RA0732.Part7
public import Solution.Catalog.Atoms5.S2N1.RA0732.Part9
public import Solution.Catalog.Atoms5.S2N1.RA0732.Part10
public import Solution.Catalog.Atoms5.S2N1.RA0732.Part11

/-!
# The refutation of $732_{1316}$, part 12
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S2N1.RA732

open Cslib.RelationAlgebra

/-- The lemmas of part 12. -/
def lemmas12 : List CycleCode.ChunkLemma :=
  [⟨5, 0o444400030243000320210003320400034130, 0, 1, 2, 2, [0o00200001523, 0o10100024351,
    0o20400051240, 0o30200142503, 0o40000021345, 0o00100003250], [0, 0, 1, 2, 3, 4, 5, 5]⟩,
   ⟨5, 0o323300040244000220110004310200043120, 0, 1, 2, 3, [0o50000013245, 0o60300315240,
    0o70000324015, 0o100300025041, 0o00200004523], [0, 1, 2, 3, 4]⟩,
   ⟨5, 0o333200040224000420420004230100023210, 0, 1, 4, 4, [0o110300015320, 0o120000020345,
    0o130100234051], [0, 1, 2]⟩]

/-- The networks of the lemmas of part 12 are well formed and occur in no representation. -/
theorem dead12 : ∀ p ∈ lemmas12.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunk _
    (auts := auts)
    (prev :=
      [lemmas7.map (fun l => (l.n, l.code)),
       lemmas9.map (fun l => (l.n, l.code)),
       lemmas10.map (fun l => (l.n, l.code)),
       lemmas11.map (fun l => (l.n, l.code))])
    (refs :=
      [(2, 0), (3, 2), (1, 4), (3, 0), (3, 1), (3, 3), (3, 4), (3, 5), (1, 9), (0, 1), (1, 6),
       (3, 6)])
    (imports :=
      [(4, 0o223000020410000230200004120), (6, 0o134230010323200440424003230240024220200423320),
       (5, 0o243200020234000320310004440400023130),
       (6, 0o322430040414400230412002130210033120400432130),
       (6, 0o134320010223400420332003240310044440400232130),
       (6, 0o231420020314400440241001120210033320100231110),
       (6, 0o442440030414200330112002110210033120300322140),
       (6, 0o244440020211100320333003140220031420400314230),
       (5, 0o312100040213000120420002130300014240), (5, 0o323100040423000230240004220200014320),
       (5, 0o224400020324000240410003230100033110),
       (6, 0o242440020441200330243002320410031330400324130)])
    (CycleCode.dead_cons dead7 <|
      CycleCode.dead_cons dead9 <|
      CycleCode.dead_cons dead10 <|
      CycleCode.dead_cons dead11 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S2N1.RA732
