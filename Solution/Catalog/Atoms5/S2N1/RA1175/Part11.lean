/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S2N1.RA1175.Base
public import Solution.Catalog.Atoms5.S2N1.RA1175.Part7
public import Solution.Catalog.Atoms5.S2N1.RA1175.Part8
public import Solution.Catalog.Atoms5.S2N1.RA1175.Part9
public import Solution.Catalog.Atoms5.S2N1.RA1175.Part10

/-!
# The refutation of $1175_{1316}$, part 11
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S2N1.RA1175

open Cslib.RelationAlgebra

/-- The lemmas of part 11. -/
def lemmas11 : List CycleCode.ChunkLemma :=
  [⟨7, 0o224134020223430220242103220221014320210432220403411130, 0, 1, 2, 2, [0o00200536741,
    0o10100015470, 0o20000324517], [0, 1, 2]⟩,
   ⟨6, 0o222230020344100240324002340320023240200413220, 0, 1, 2, 2, [0o10200032654,
    0o11300026054], [0, 1]⟩,
   ⟨6, 0o324430040222300220322003240310032240400442130, 0, 1, 1, 2, [0o31400065031,
    0o10200015630, 0o40100145362, 0o30400060531, 0o11200051630, 0o50000423056], [0, 1, 0, 1, 2, 3,
    4, 0, 1, 0, 1, 5]⟩,
   ⟨5, 0o324300040221000220210003220400041130, 0, 1, 2, 2, [0o60000342015, 0o70000304215,
    0o11100041250], [0, 1, 2]⟩,
   ⟨5, 0o222100020243000220340002340300014340, 0, 1, 2, 2, [0o100200320541, 0o110200302541,
    0o10100021450, 0o11100012450], [0, 1, 2, 3]⟩]

/-- The networks of the lemmas of part 11 are well formed and occur in no representation. -/
theorem dead11 : ∀ p ∈ lemmas11.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunk _
    (auts := auts)
    (prev :=
      [lemmas7.map (fun l => (l.n, l.code)),
       lemmas8.map (fun l => (l.n, l.code)),
       lemmas9.map (fun l => (l.n, l.code)),
       lemmas10.map (fun l => (l.n, l.code))])
    (refs :=
      [(1, 2), (3, 0), (0, 6), (3, 1), (0, 8), (2, 2), (2, 5), (3, 2), (2, 7), (2, 6)])
    (imports :=
      [(6, 0o221240020342200240123001310420022230200324220),
       (5, 0o322400040223000220310002240200034120),
       (6, 0o222230020342400240224002320410022230200433120),
       (5, 0o114200010423000130240003220200024320),
       (6, 0o232240020423200430234002220430024430200323420),
       (6, 0o223430020413400230224004120410034230300433140),
       (6, 0o421240030234100220123001410320023240200314220),
       (6, 0o142230010413200330241002120240024320200421320),
       (6, 0o231240020412300430214001120420022130200343220),
       (6, 0o321240040321400240123001210320021240200334220)])
    (CycleCode.dead_cons dead7 <|
      CycleCode.dead_cons dead8 <|
      CycleCode.dead_cons dead9 <|
      CycleCode.dead_cons dead10 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S2N1.RA1175
