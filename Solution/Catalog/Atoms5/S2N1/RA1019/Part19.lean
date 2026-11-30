/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S2N1.RA1019.Base
public import Solution.Catalog.Atoms5.S2N1.RA1019.Part4
public import Solution.Catalog.Atoms5.S2N1.RA1019.Part14
public import Solution.Catalog.Atoms5.S2N1.RA1019.Part16
public import Solution.Catalog.Atoms5.S2N1.RA1019.Part18

/-!
# The refutation of $1019_{1316}$, part 19
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S2N1.RA1019

open Cslib.RelationAlgebra

/-- The lemmas of part 19. -/
def lemmas19 : List CycleCode.ChunkLemma :=
  [⟨6, 0o211130020111300110234001120410011430200443120, 0, 1, 1, 1, [0o00005430216,
    0o11003251406, 0o20200004621], [0, 1, 2]⟩,
   ⟨6, 0o412210030211200120112002110210021120400122130, 0, 1, 3, 4, [0o30606453201], [0]⟩,
   ⟨6, 0o114310010211200120112003110210041120300122140, 0, 1, 4, 3, [0o40101245360,
    0o50500652143, 0o60300006523], [0, 1, 2]⟩]

/-- The networks of the lemmas of part 19 are well formed and occur in no representation. -/
theorem dead19 : ∀ p ∈ lemmas19.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunk _
    (auts := auts)
    (prev :=
      [lemmas4.map (fun l => (l.n, l.code)),
       lemmas14.map (fun l => (l.n, l.code)),
       lemmas16.map (fun l => (l.n, l.code)),
       lemmas18.map (fun l => (l.n, l.code))])
    (refs :=
      [(3, 1), (2, 1), (0, 0), (3, 2), (3, 8), (1, 4), (0, 1)])
    (imports :=
      [(7, 0o213114020131140110423204430121011210420114230103321210),
       (7, 0o214131020131140110124203410121011210420413230101321210),
       (4, 0o411000030410000130400001130),
       (7, 0o313144040321210140121204210121011210120321210303121240),
       (7, 0o214143020131110110123203410121011210320314240304121240),
       (7, 0o411422030243110120431101330211034420110211110202111120),
       (4, 0o441000030410000330100001110)])
    (CycleCode.dead_cons dead4 <|
      CycleCode.dead_cons dead14 <|
      CycleCode.dead_cons dead16 <|
      CycleCode.dead_cons dead18 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S2N1.RA1019
