/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S2N1.RA0694.Base
public import Solution.Catalog.Atoms5.S2N1.RA0694.Part0

/-!
# The refutation of $694_{1316}$, part 1
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S2N1.RA694

open Cslib.RelationAlgebra

/-- The lemmas of part 1. -/
def lemmas1 : List CycleCode.ChunkLemma :=
  [⟨5, 0o121100010123000210410001230100014110, 0, 1, 4, 4, [0o00300305214, 0o10300215340], [0,
    1]⟩,
   ⟨5, 0o321100040432000230310001440100012110, 0, 1, 3, 3, [0o20300305214, 0o30300215340], [0,
    1]⟩,
   ⟨5, 0o441100030224000320420001230100013210, 0, 1, 3, 3, [0o40200203514, 0o50300315240], [0,
    1]⟩]

/-- The networks of the lemmas of part 1 are well formed and occur in no representation. -/
theorem dead1 : ∀ p ∈ lemmas1.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunk _
    (auts := auts)
    (prev :=
      [lemmas0.map (fun l => (l.n, l.code))])
    (refs :=
      [(0, 1), (0, 0), (0, 3), (0, 2), (0, 4), (0, 5)])
    (imports :=
      [(6, 0o331210040411100430242001120420021330100112210),
       (6, 0o431210030321100440213001220130021110100114410),
       (6, 0o224340020311100240232003120320041440100312210),
       (6, 0o343210040441100330414004330420021130100113210),
       (6, 0o221430020331100240423001430310031240100414110),
       (6, 0o222340020431100230424002430320041240100313210)])
    (CycleCode.dead_cons dead0 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S2N1.RA694
