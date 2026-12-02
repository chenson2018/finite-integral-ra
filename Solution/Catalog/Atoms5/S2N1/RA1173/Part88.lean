/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S2N1.RA1173.Base
public import Solution.Catalog.Atoms5.S2N1.RA1173.Part87

/-!
# The refutation of $1173_{1316}$, part 88
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S2N1.RA1173

open Cslib.RelationAlgebra

/-- The lemmas of part 88. -/
def lemmas88 : List CycleCode.ChunkLemma :=
  [⟨5, 0o111100010422000130220001220400012230, 0, 1, 2, 4, [0o00200432510, 0o10300435210,
    0o20300435210], [0, 1, 2]⟩,
   ⟨5, 0o111100010224000120320001240300013240, 0, 1, 2, 2, [0o30200241530, 0o40500513024,
    0o41500502134], [0, 1, 2]⟩]

/-- The networks of the lemmas of part 88 are well formed and occur in no representation. -/
theorem dead88 : ∀ p ∈ lemmas88.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunk _
    (auts := auts)
    (prev :=
      [lemmas87.map (fun l => (l.n, l.code))])
    (refs :=
      [(0, 0), (0, 1), (0, 2), (0, 3), (0, 4)])
    (imports :=
      [(6, 0o111110010442200130422001330420012230400122230),
       (6, 0o131110010442200430342001340220012320400122230),
       (6, 0o141110010442200330342001340220012320400122230),
       (6, 0o134220010111100410223003120420021230400214230),
       (6, 0o242340020234100320421002430210043220100311110)])
    (CycleCode.dead_cons dead87 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S2N1.RA1173
