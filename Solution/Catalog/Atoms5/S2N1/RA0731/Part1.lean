/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S2N1.RA0731.Base
public import Solution.Catalog.Atoms5.S2N1.RA0731.Part0

/-!
# The refutation of $731_{1316}$, part 1
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S2N1.RA731

open Cslib.RelationAlgebra

/-- The lemmas of part 1. -/
def lemmas1 : List CycleCode.ChunkLemma :=
  [⟨5, 0o321400040431000230410001430100031110, 0, 1, 4, 4, [0o00300205431, 0o10300215340,
    0o20100213054], [0, 1, 2]⟩,
   ⟨5, 0o333100040233000420210004420400014130, 0, 1, 1, 4, [0o30300315240, 0o40200203514], [0,
    1]⟩,
   ⟨5, 0o213300020423000130310004240200044120, 0, 1, 1, 4, [0o50400153042, 0o60000341025], [0,
    1]⟩]

/-- The networks of the lemmas of part 1 are well formed and occur in no representation. -/
theorem dead1 : ∀ p ∈ lemmas1.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunk _
    (auts := auts)
    (prev :=
      [lemmas0.map (fun l => (l.n, l.code))])
    (refs :=
      [(0, 10), (0, 11), (0, 12), (0, 14), (0, 15), (0, 19), (0, 18)])
    (imports :=
      [(6, 0o122340010431100230314002440310041140300313140),
       (6, 0o433210030341100440413004330410021130400114130),
       (6, 0o431320030413100430134001110430044430400213430),
       (6, 0o342430040324400340241002220410033330100431110),
       (6, 0o123240010413100230134004110430024430400313430),
       (6, 0o322440040213400220324002140410034230100333110),
       (6, 0o223410020331100240243004420110031310400114130)])
    (CycleCode.dead_cons dead0 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S2N1.RA731
