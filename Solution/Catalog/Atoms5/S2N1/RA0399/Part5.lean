/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S2N1.RA0399.Base
public import Solution.Catalog.Atoms5.S2N1.RA0399.Part0
public import Solution.Catalog.Atoms5.S2N1.RA0399.Part2
public import Solution.Catalog.Atoms5.S2N1.RA0399.Part4

/-!
# The refutation of $399_{1316}$, part 5
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S2N1.RA399

open Cslib.RelationAlgebra

/-- The lemmas of part 5. -/
def lemmas5 : List CycleCode.ChunkLemma :=
  [⟨5, 0o123200010232000220310004440400022130, 0, 1, 1, 1, [0o00300045213, 0o10000423015,
    0o10000324015, 0o20500542013], [0, 1, 2, 3]⟩]

/-- The networks of the lemmas of part 5 are well formed and occur in no representation. -/
theorem dead5 : ∀ p ∈ lemmas5.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunk _
    (auts := auts)
    (prev :=
      [lemmas0.map (fun l => (l.n, l.code)),
       lemmas2.map (fun l => (l.n, l.code)),
       lemmas4.map (fun l => (l.n, l.code))])
    (refs :=
      [(1, 1), (0, 1), (2, 0)])
    (imports :=
      [(6, 0o211320020423100130413001230320044140400214230),
       (6, 0o212340020213400120231002120310044440100331110),
       (6, 0o331130040223100420132001210320014440400412230)])
    (CycleCode.dead_cons dead0 <|
      CycleCode.dead_cons dead2 <|
      CycleCode.dead_cons dead4 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S2N1.RA399
