/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S0N2.RA0040.Base
public import Solution.Catalog.Atoms5.S0N2.RA0040.Part2
public import Solution.Catalog.Atoms5.S0N2.RA0040.Part3
public import Solution.Catalog.Atoms5.S0N2.RA0040.Part4
public import Solution.Catalog.Atoms5.S0N2.RA0040.Part6

/-!
# The refutation of $40_{83}$, part 7
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S0N2.RA40

open Cslib.RelationAlgebra

/-- The lemmas of part 7. -/
def lemmas7 : List CycleCode.ChunkLemma :=
  [⟨5, 0o124400020213000110320003240100034120, 0, 1, 2, 2, [0o00200042531, 0o10300005143,
    0o01200143520, 0o11300015042], [0, 1, 2, 3]⟩,
   ⟨5, 0o123400020213000110320004240300034140, 0, 1, 2, 2, [0o20000034215, 0o30300415302], [0,
    1]⟩,
   ⟨5, 0o414300030212000210320003240400041130, 0, 1, 2, 2, [0o40400452013, 0o50000432015,
    0o60000430215, 0o70300425013], [0, 1, 2, 3]⟩,
   ⟨5, 0o314200040312000240320003240400011130, 0, 1, 2, 2, [0o100200240531, 0o110300425013,
    0o120300425013, 0o130000243015, 0o10000024015, 0o140000432015], [0, 1, 2, 3, 4, 5, 4]⟩,
   ⟨5, 0o222100010123000120310001140400024230, 0, 1, 1, 1, [0o150300405213, 0o01100213450], [0,
    1]⟩]

/-- The networks of the lemmas of part 7 are well formed and occur in no representation. -/
theorem dead7 : ∀ p ∈ lemmas7.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunk _
    (auts := auts)
    (prev :=
      [lemmas2.map (fun l => (l.n, l.code)),
       lemmas3.map (fun l => (l.n, l.code)),
       lemmas4.map (fun l => (l.n, l.code)),
       lemmas6.map (fun l => (l.n, l.code))])
    (refs :=
      [(3, 1), (1, 1), (3, 2), (0, 14), (2, 7), (3, 4), (3, 3), (2, 8), (2, 12), (3, 8), (3, 9),
       (3, 6), (3, 7), (0, 19)])
    (imports :=
      [(6, 0o312420040221400210213001110320032240100134120),
       (5, 0o223400010243000110320004340100034120),
       (6, 0o431420030221400410232002110320032440100131120),
       (6, 0o311420040123400220213002110320034240100134120),
       (6, 0o413440030112400220231004210310031440200332210),
       (6, 0o413410030221400210232004110320032440100231120),
       (6, 0o431420030221400410132002120320032440100131120),
       (6, 0o143440020223100310123004120310034140200324210),
       (6, 0o222430010223400110213001110320034240100434120),
       (6, 0o132430020223400410123001120310034140200434210),
       (6, 0o142430020223400310123001120310034140200434210),
       (6, 0o242340010324200340213001110320043240100314120),
       (6, 0o312420040321400240234001110320032440100133120),
       (6, 0o132220020123400420213001110320014240100134120)])
    (CycleCode.dead_cons dead2 <|
      CycleCode.dead_cons dead3 <|
      CycleCode.dead_cons dead4 <|
      CycleCode.dead_cons dead6 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S0N2.RA40
