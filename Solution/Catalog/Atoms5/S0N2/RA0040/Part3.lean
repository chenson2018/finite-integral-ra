/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S0N2.RA0040.Base
public import Solution.Catalog.Atoms5.S0N2.RA0040.Part0
public import Solution.Catalog.Atoms5.S0N2.RA0040.Part1
public import Solution.Catalog.Atoms5.S0N2.RA0040.Part2

/-!
# The refutation of $40_{83}$, part 3
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S0N2.RA40

open Cslib.RelationAlgebra

/-- The lemmas of part 3. -/
def lemmas3 : List CycleCode.ChunkLemma :=
  [⟨5, 0o143100020231000310210004410400022230, 0, 1, 1, 1, [0o00000402315, 0o10000203415,
    0o20000420315], [0, 1, 2]⟩,
   ⟨5, 0o223400010243000110320004340100034120, 0, 1, 2, 2, [0o30400050214, 0o40200302541,
    0o50300145302, 0o60300145302, 0o70200413520], [0, 1, 0, 2, 3, 4]⟩,
   ⟨5, 0o213200010321000240320004140400012130, 0, 1, 4, 1, [0o100500520413], [0]⟩]

/-- The networks of the lemmas of part 3 are well formed and occur in no representation. -/
theorem dead3 : ∀ p ∈ lemmas3.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunk _
    (auts := auts)
    (prev :=
      [lemmas0.map (fun l => (l.n, l.code)),
       lemmas1.map (fun l => (l.n, l.code)),
       lemmas2.map (fun l => (l.n, l.code))])
    (refs :=
      [(2, 2), (2, 0), (2, 1), (1, 0), (0, 8), (2, 7), (2, 8), (2, 6), (2, 16)])
    (imports :=
      [(6, 0o141340020223100310123002120310044140200324210),
       (6, 0o113240020223100210231004110310014440200322210),
       (6, 0o411340030112400220231002210310041440200332210),
       (5, 0o112100020123000220310001140400024230),
       (6, 0o322140040123200120213001110320024240300314140),
       (6, 0o413140030124200220213004110320023240100314120),
       (6, 0o413140030224200210213004110320023240100314120),
       (6, 0o322240040314100140223001210310013140200324210),
       (6, 0o131110020223400410132002120320024440100231120)])
    (CycleCode.dead_cons dead0 <|
      CycleCode.dead_cons dead1 <|
      CycleCode.dead_cons dead2 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S0N2.RA40
