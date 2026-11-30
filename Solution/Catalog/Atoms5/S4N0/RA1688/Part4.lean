/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S4N0.RA1688.Base
public import Solution.Catalog.Atoms5.S4N0.RA1688.Part2
public import Solution.Catalog.Atoms5.S4N0.RA1688.Part3

/-!
# The refutation of $1688_{3013}$, part 4
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S4N0.RA1688

open Cslib.RelationAlgebra

/-- The lemmas of part 4. -/
def lemmas4 : List CycleCode.ChunkLemma :=
  [⟨5, 0o224300020421000240230004220100031310, 0, 1, 4, 2, [0o00200004521, 0o10300405321], [0,
    1]⟩,
   ⟨5, 0o232400020234000320310002330100044110, 0, 1, 2, 3, [0o20200231504], [0]⟩,
   ⟨5, 0o223300020323000230320003230200033220, 0, 1, 2, 2, [0o30000214305, 0o40300005432,
    0o40300005341, 0o50100214350, 0o40300005240, 0o50100304251], [0, 1, 2, 3, 4, 5]⟩,
   ⟨5, 0o214300020342000130420004440400032240, 0, 1, 2, 2, [0o00100001250, 0o60200004503], [0,
    1]⟩,
   ⟨5, 0o232400020224000320310002230100044110, 0, 1, 2, 3, [0o70200421503], [0]⟩]

/-- The networks of the lemmas of part 4 are well formed and occur in no representation. -/
theorem dead4 : ∀ p ∈ lemmas4.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunk _
    (auts := auts)
    (prev :=
      [lemmas2.map (fun l => (l.n, l.code)),
       lemmas3.map (fun l => (l.n, l.code))])
    (refs :=
      [(0, 1), (1, 0), (1, 4), (1, 5), (0, 3), (1, 6), (0, 0), (1, 7)])
    (imports :=
      [(4, 0o424000040420000240200004220), (6, 0o312240030413100140342002130420023440200412220),
       (6, 0o231130020314200330312001130210014120400322140),
       (6, 0o323220030322200230232003220320022330200222220), (4, 0o322000030220000220300002230),
       (6, 0o323220030322200230233003220330022330200223320), (4, 0o232000020240000320200002420),
       (6, 0o321420030311200230312001130210041120400222140)])
    (CycleCode.dead_cons dead2 <|
      CycleCode.dead_cons dead3 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S4N0.RA1688
