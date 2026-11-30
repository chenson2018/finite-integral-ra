/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S2N1.RA0732.Base
public import Solution.Catalog.Atoms5.S2N1.RA0732.Part0
public import Solution.Catalog.Atoms5.S2N1.RA0732.Part1
public import Solution.Catalog.Atoms5.S2N1.RA0732.Part5
public import Solution.Catalog.Atoms5.S2N1.RA0732.Part6

/-!
# The refutation of $732_{1316}$, part 7
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S2N1.RA732

open Cslib.RelationAlgebra

/-- The lemmas of part 7. -/
def lemmas7 : List CycleCode.ChunkLemma :=
  [⟨5, 0o321300040422000230310001240400042130, 0, 1, 4, 4, [0o00500503214, 0o10100134052,
    0o20500503214, 0o30400053214, 0o30500513402, 0o40500513402, 0o50500514320], [0, 1, 2, 3, 4, 5,
    6]⟩,
   ⟨5, 0o323100040423000230240004220200014320, 0, 1, 3, 4, [0o60300235140, 0o70100203154,
    0o100100203154], [0, 1, 2]⟩,
   ⟨5, 0o412400030224000120310002240400033130, 0, 1, 2, 2, [0o110100013452, 0o120400153402,
    0o130400153402], [0, 1, 2]⟩]

/-- The networks of the lemmas of part 7 are well formed and occur in no representation. -/
theorem dead7 : ∀ p ∈ lemmas7.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunk _
    (auts := auts)
    (prev :=
      [lemmas0.map (fun l => (l.n, l.code)),
       lemmas1.map (fun l => (l.n, l.code)),
       lemmas5.map (fun l => (l.n, l.code)),
       lemmas6.map (fun l => (l.n, l.code))])
    (refs :=
      [(1, 3), (3, 0), (1, 4), (1, 5), (0, 2), (2, 0), (1, 8), (3, 1), (0, 9), (3, 3), (3, 4),
       (2, 5)])
    (imports :=
      [(6, 0o311410040213400120424001130320034240100133210),
       (6, 0o214340020421400130342003240410041330100332110),
       (6, 0o321410040213400220424001130320034240100133210),
       (6, 0o421340030214400220424001130320043240100333210),
       (6, 0o422340030214400220424002130320043240100333210),
       (6, 0o442430030124400310323002240420033230100434210),
       (6, 0o322240040124300210434002230420023430100343210),
       (6, 0o432320030423100430234002220340044440100213310),
       (6, 0o432320030423100430234002220340044440400213330),
       (6, 0o333210040222400420342004240410022330100132110),
       (6, 0o222440020222400220342002240410032330100332110),
       (6, 0o222440020232400220342002440410032330100332110)])
    (CycleCode.dead_cons dead0 <|
      CycleCode.dead_cons dead1 <|
      CycleCode.dead_cons dead5 <|
      CycleCode.dead_cons dead6 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S2N1.RA732
