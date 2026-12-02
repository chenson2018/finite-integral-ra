/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S2N1.RA0739.Base
public import Solution.Catalog.Atoms5.S2N1.RA0739.Part0
public import Solution.Catalog.Atoms5.S2N1.RA0739.Part1
public import Solution.Catalog.Atoms5.S2N1.RA0739.Part8
public import Solution.Catalog.Atoms5.S2N1.RA0739.Part10

/-!
# The refutation of $739_{1316}$, part 11
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S2N1.RA739

open Cslib.RelationAlgebra

/-- The lemmas of part 11. -/
def lemmas11 : List CycleCode.ChunkLemma :=
  [⟨6, 0o242240020434400330311002440110023110400331130, 0, 1, 1, 3, [0o00000520346,
    0o10000235046, 0o20500610354, 0o30200403615, 0o40500610345], [0, 1, 2, 3, 3, 4]⟩,
   ⟨6, 0o313330040432200130113004410220042120300424240, 0, 1, 3, 3, [0o30200053614,
    0o50500653420, 0o50200253614], [0, 1, 0, 2]⟩]

/-- The networks of the lemmas of part 11 are well formed and occur in no representation. -/
theorem dead11 : ∀ p ∈ lemmas11.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunk _
    (auts := auts)
    (prev :=
      [lemmas0.map (fun l => (l.n, l.code)),
       lemmas1.map (fun l => (l.n, l.code)),
       lemmas8.map (fun l => (l.n, l.code)),
       lemmas10.map (fun l => (l.n, l.code))])
    (refs :=
      [(2, 1), (2, 2), (1, 56), (3, 0), (0, 35), (2, 0)])
    (imports :=
      [(6, 0o244210020144200310131003310320023440100121210),
       (6, 0o421420030313200240422001130310034240100222110),
       (6, 0o312310040412300130133002110330042440200144420),
       (6, 0o443420030113300310313004140320034140200244220),
       (6, 0o314320040413200130133003110330044440200224420),
       (6, 0o412240030133300110313002440320024140200344220)])
    (CycleCode.dead_cons dead0 <|
      CycleCode.dead_cons dead1 <|
      CycleCode.dead_cons dead8 <|
      CycleCode.dead_cons dead10 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S2N1.RA739
