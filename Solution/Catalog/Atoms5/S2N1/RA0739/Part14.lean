/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S2N1.RA0739.Base
public import Solution.Catalog.Atoms5.S2N1.RA0739.Part1
public import Solution.Catalog.Atoms5.S2N1.RA0739.Part6
public import Solution.Catalog.Atoms5.S2N1.RA0739.Part10
public import Solution.Catalog.Atoms5.S2N1.RA0739.Part13

/-!
# The refutation of $739_{1316}$, part 14
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S2N1.RA739

open Cslib.RelationAlgebra

/-- The lemmas of part 14. -/
def lemmas14 : List CycleCode.ChunkLemma :=
  [⟨6, 0o313120040324400140243004220410013330400234130, 0, 1, 1, 3, [0o00500615432,
    0o10300516432, 0o20500614532, 0o30400165432, 0o40500604215, 0o50400164532, 0o60100532064,
    0o70500614523], [0, 1, 2, 3, 4, 5, 6, 7]⟩,
   ⟨6, 0o331210040234400420214001420340023140100133310, 0, 1, 4, 1, [0o00500605423,
    0o10300506423, 0o20500604523, 0o30400065423, 0o100500604532, 0o50400064523, 0o60100523164,
    0o70500604532], [0, 1, 2, 3, 4, 5, 6, 7]⟩]

/-- The networks of the lemmas of part 14 are well formed and occur in no representation. -/
theorem dead14 : ∀ p ∈ lemmas14.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunk _
    (auts := auts)
    (prev :=
      [lemmas1.map (fun l => (l.n, l.code)),
       lemmas6.map (fun l => (l.n, l.code)),
       lemmas10.map (fun l => (l.n, l.code)),
       lemmas13.map (fun l => (l.n, l.code))])
    (refs :=
      [(0, 32), (0, 31), (0, 33), (3, 0), (0, 57), (2, 1), (0, 42), (0, 52), (1, 8)])
    (imports :=
      [(6, 0o321130040133300210313001440320014140200444220),
       (6, 0o123130010433300230313004440320014140200444220),
       (6, 0o334130040313300440432003130130014410200442420),
       (6, 0o413330030113300110313004140320044140200444220),
       (6, 0o113320010313200140244004120440044330100223310),
       (6, 0o431330030313300440432001130130044410200442420),
       (6, 0o132230010234400420142002410130023310300432440),
       (6, 0o334330040313300440423003130310044240200444120),
       (6, 0o312330040313300140423002130310044240200444120)])
    (CycleCode.dead_cons dead1 <|
      CycleCode.dead_cons dead6 <|
      CycleCode.dead_cons dead10 <|
      CycleCode.dead_cons dead13 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S2N1.RA739
