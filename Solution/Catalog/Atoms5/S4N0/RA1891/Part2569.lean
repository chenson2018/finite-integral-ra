/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S4N0.RA1891.Base
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1267
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1542
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2515
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2563
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2568

/-!
# The refutation of $1891_{3013}$, part 2569
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S4N0.RA1891

open Cslib.RelationAlgebra

/-- The lemmas of part 2569. -/
def lemmas2569 : List CycleCode.ChunkLemma :=
  [⟨7, 0o133441010134340310443303340341044430310433430401431140, 0, 1, 1, 2, [0o01026041537,
    0o11365427103, 0o20160541273, 0o30236152704, 0o40164053271, 0o50300327504], [0, 1, 2, 3, 4,
    5]⟩]

/-- The networks of the lemmas of part 2569 are well formed and occur in no representation. -/
theorem dead2569 : ∀ p ∈ lemmas2569.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunk _
    (auts := auts)
    (prev :=
      [lemmas1267.map (fun l => (l.n, l.code)),
       lemmas1542.map (fun l => (l.n, l.code)),
       lemmas2515.map (fun l => (l.n, l.code)),
       lemmas2563.map (fun l => (l.n, l.code)),
       lemmas2568.map (fun l => (l.n, l.code))])
    (refs :=
      [(0, 3), (1, 8), (0, 4), (3, 11), (4, 1), (2, 0)])
    (imports :=
      [(8, 0o313434230143142110433113440413143340432313140424413340222112220),
       (8, 0o143231410131434410324433330241421220212344420331341130144342310),
       (8, 0o113442310434111140134233310342444330324414430232122220231344320),
       (8, 0o343341430414413440332433130434134340314442330111144110343314130),
       (8, 0o311344430314433130411141140341334130344441430334311430243434320),
       (6, 0o343140030341400430313003430410011140300443130)])
    (CycleCode.dead_cons dead1267 <|
      CycleCode.dead_cons dead1542 <|
      CycleCode.dead_cons dead2515 <|
      CycleCode.dead_cons dead2563 <|
      CycleCode.dead_cons dead2568 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S4N0.RA1891
