/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S2N1.RA0758.Base
public import Solution.Catalog.Atoms5.S2N1.RA0758.Part20
public import Solution.Catalog.Atoms5.S2N1.RA0758.Part30
public import Solution.Catalog.Atoms5.S2N1.RA0758.Part32
public import Solution.Catalog.Atoms5.S2N1.RA0758.Part40
public import Solution.Catalog.Atoms5.S2N1.RA0758.Part42

/-!
# The refutation of $758_{1316}$, part 43
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S2N1.RA758

open Cslib.RelationAlgebra

/-- The lemmas of part 43. -/
def lemmas43 : List CycleCode.ChunkLemma :=
  [⟨5, 0o321400040431000230410001430100031110, 0, 1, 2, 2, [0o00500542130], [0]⟩,
   ⟨5, 0o344400040431000330410003430100031110, 0, 1, 2, 2, [0o11400251340, 0o21300045213,
    0o31100412053, 0o40300215043], [0, 1, 2, 3]⟩,
   ⟨5, 0o344100040341000340310003340400011130, 0, 1, 2, 2, [0o50300105234, 0o60300415230,
    0o70300415230], [0, 1, 2]⟩]

/-- The networks of the lemmas of part 43 are well formed and occur in no representation. -/
theorem dead43 : ∀ p ∈ lemmas43.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunk _
    (auts := auts)
    (prev :=
      [lemmas20.map (fun l => (l.n, l.code)),
       lemmas30.map (fun l => (l.n, l.code)),
       lemmas32.map (fun l => (l.n, l.code)),
       lemmas40.map (fun l => (l.n, l.code)),
       lemmas42.map (fun l => (l.n, l.code))])
    (refs :=
      [(4, 0), (2, 2), (1, 1), (2, 3), (4, 1), (3, 1), (0, 6), (4, 2)])
    (imports :=
      [(6, 0o332420040213400420431002130410034430100231110),
       (6, 0o234410020221200420341003240310031340300121140),
       (6, 0o421110030233400220222001420340014240300132340),
       (6, 0o333140040412300430134004110210012420300343140),
       (6, 0o441330030213400320234001120310044440300433140),
       (6, 0o424330030211100220222003120430041230400412430),
       (6, 0o424310030243400220432003330410044430100132110),
       (6, 0o444310030243400320432003330410044430100132110)])
    (CycleCode.dead_cons dead20 <|
      CycleCode.dead_cons dead30 <|
      CycleCode.dead_cons dead32 <|
      CycleCode.dead_cons dead40 <|
      CycleCode.dead_cons dead42 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S2N1.RA758
