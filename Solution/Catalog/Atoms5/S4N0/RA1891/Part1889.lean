/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S4N0.RA1891.Base
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part258
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1856
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1879
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1884
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1886
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1888

/-!
# The refutation of $1891_{3013}$, part 1889
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S4N0.RA1891

open Cslib.RelationAlgebra

/-- The lemmas of part 1889. -/
def lemmas1889 : List CycleCode.ChunkLemma :=
  [⟨7, 0o311424030341140130434401440421041340430214240104441310, 0, 1, 2, 3, [0o01334067215,
    0o10126103574, 0o21607256134, 0o31771246350, 0o40434276150, 0o50770321654], [0, 1, 2, 3, 4,
    5]⟩]

/-- The networks of the lemmas of part 1889 are well formed and occur in no representation. -/
theorem dead1889 : ∀ p ∈ lemmas1889.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunk _
    (auts := auts)
    (prev :=
      [lemmas258.map (fun l => (l.n, l.code)),
       lemmas1856.map (fun l => (l.n, l.code)),
       lemmas1879.map (fun l => (l.n, l.code)),
       lemmas1884.map (fun l => (l.n, l.code)),
       lemmas1886.map (fun l => (l.n, l.code)),
       lemmas1888.map (fun l => (l.n, l.code))])
    (refs :=
      [(4, 5), (0, 7), (5, 0), (1, 11), (3, 1), (2, 16)])
    (imports :=
      [(8, 0o311132330311434130324131130232411220142344310312312430134342110),
       (8, 0o443411340241321420121343410142441210424131440231232220131444310),
       (8, 0o243311320131423410133343310413431340211143120231233120333441330),
       (8, 0o413143240332211130433143340134312310143423310313114430321433130),
       (8, 0o443124140341434430344133430131211410234244320114311310414324140),
       (8, 0o233314420131444310421443340441331240214141420314441130344434130)])
    (CycleCode.dead_cons dead258 <|
      CycleCode.dead_cons dead1856 <|
      CycleCode.dead_cons dead1879 <|
      CycleCode.dead_cons dead1884 <|
      CycleCode.dead_cons dead1886 <|
      CycleCode.dead_cons dead1888 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S4N0.RA1891
