/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S2N1.RA0399.Base
public import Solution.Catalog.Atoms5.S2N1.RA0399.Part0
public import Solution.Catalog.Atoms5.S2N1.RA0399.Part2
public import Solution.Catalog.Atoms5.S2N1.RA0399.Part3

/-!
# The refutation of $399_{1316}$, part 4
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S2N1.RA399

open Cslib.RelationAlgebra

/-- The lemmas of part 4. -/
def lemmas4 : List CycleCode.ChunkLemma :=
  [⟨6, 0o331130040223100420132001210320014440400412230, 0, 1, 1, 1, [0o00000342016,
    0o00000243016, 0o10300036412, 0o20606032451, 0o20105240361], [0, 0, 1, 1, 2, 3, 4]⟩]

/-- The networks of the lemmas of part 4 are well formed and occur in no representation. -/
theorem dead4 : ∀ p ∈ lemmas4.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunk _
    (auts := auts)
    (prev :=
      [lemmas0.map (fun l => (l.n, l.code)),
       lemmas2.map (fun l => (l.n, l.code)),
       lemmas3.map (fun l => (l.n, l.code))])
    (refs :=
      [(0, 1), (1, 1), (2, 2)])
    (imports :=
      [(6, 0o212340020213400120231002120310044440100331110),
       (6, 0o211320020423100130413001230320044140400214230),
       (7, 0o133341010221430420124304210213041220430333130101444410)])
    (CycleCode.dead_cons dead0 <|
      CycleCode.dead_cons dead2 <|
      CycleCode.dead_cons dead3 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S2N1.RA399
