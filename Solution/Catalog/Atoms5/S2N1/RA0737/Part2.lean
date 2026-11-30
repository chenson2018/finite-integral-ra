/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S2N1.RA0737.Base
public import Solution.Catalog.Atoms5.S2N1.RA0737.Part0
public import Solution.Catalog.Atoms5.S2N1.RA0737.Part1

/-!
# The refutation of $737_{1316}$, part 2
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S2N1.RA737

open Cslib.RelationAlgebra

/-- The lemmas of part 2. -/
def lemmas2 : List CycleCode.ChunkLemma :=
  [⟨6, 0o443310030244100320441004330210043320100111110, 0, 1, 4, 2, [0o00000045316,
    0o10000042356, 0o20100531260, 0o30100531260, 0o20100541260, 0o30100541260], [0, 1, 2, 3, 4,
    5]⟩,
   ⟨6, 0o433110030332100440221004420110012210300111140, 0, 1, 1, 3, [0o40200002634], [0]⟩,
   ⟨6, 0o433210030332100440221004420110022210300111140, 0, 1, 1, 3, [0o40200002634], [0]⟩,
   ⟨6, 0o433420030333100440231004420310034440300211140, 0, 1, 1, 2, [0o00300036250], [0]⟩,
   ⟨6, 0o344310040332400340241003420410042330100131110, 0, 1, 4, 2, [0o00000035216,
    0o10000034256, 0o50100031260, 0o30100153260, 0o60100513260, 0o30100152360, 0o60100512360], [0,
    1, 0, 2, 2, 3, 4, 5, 6]⟩]

/-- The networks of the lemmas of part 2 are well formed and occur in no representation. -/
theorem dead2 : ∀ p ∈ lemmas2.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunk _
    (auts := auts)
    (prev :=
      [lemmas0.map (fun l => (l.n, l.code)),
       lemmas1.map (fun l => (l.n, l.code))])
    (refs :=
      [(1, 0), (1, 1), (0, 0), (0, 1), (1, 3), (1, 2), (0, 11)])
    (imports :=
      [(5, 0o324100040431000230410003430200011120), (5, 0o423100030341000240310004340200011120),
       (6, 0o433110030441100430221004320110011210300111140),
       (6, 0o433210030441100430221004320110021210300111140),
       (5, 0o111100010224000120320001240400013230), (5, 0o421100030321000240110001210300011140),
       (6, 0o344210040332100340221003420110022210300111140)])
    (CycleCode.dead_cons dead0 <|
      CycleCode.dead_cons dead1 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S2N1.RA737
