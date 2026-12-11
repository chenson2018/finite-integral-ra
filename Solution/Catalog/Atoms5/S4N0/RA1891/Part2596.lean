/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S4N0.RA1891.Base
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part378
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part484
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2174
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2593
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2595

/-!
# The refutation of $1891_{3013}$, part 2596
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S4N0.RA1891

open Cslib.RelationAlgebra

/-- The lemmas of part 2596. -/
def lemmas2596 : List CycleCode.ChunkLemma :=
  [⟨7, 0o312132030433410140331402330134013310430341340302144330, 0, 1, 4, 4, [0o00565740123,
    0o10362057314, 0o20627603541, 0o30302537641, 0o40617460523, 0o50003126457], [0, 1, 2, 3, 4,
    5]⟩]

/-- The networks of the lemmas of part 2596 are well formed and occur in no representation. -/
theorem dead2596 : ∀ p ∈ lemmas2596.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunk _
    (auts := auts)
    (prev :=
      [lemmas378.map (fun l => (l.n, l.code)),
       lemmas484.map (fun l => (l.n, l.code)),
       lemmas2174.map (fun l => (l.n, l.code)),
       lemmas2593.map (fun l => (l.n, l.code)),
       lemmas2595.map (fun l => (l.n, l.code))])
    (refs :=
      [(2, 5), (0, 26), (0, 28), (1, 13), (3, 2), (4, 0)])
    (imports :=
      [(8, 0o341231230141433410144311410413321440334344130431333340123134310),
       (8, 0o123123110333143230144343310134413410142214310333434430113442310),
       (8, 0o313133430441124140223133420414311240333313130443214340144333410),
       (8, 0o314424330313134130323444130123343210124213210134343210134434310),
       (8, 0o413344340214133120144333110231234420134414310334331330133324310),
       (8, 0o433241440312333330431443140133322310131431310421343340243431220)])
    (CycleCode.dead_cons dead378 <|
      CycleCode.dead_cons dead484 <|
      CycleCode.dead_cons dead2174 <|
      CycleCode.dead_cons dead2593 <|
      CycleCode.dead_cons dead2595 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S4N0.RA1891
