/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S2N1.RA0399.Base
public import Solution.Catalog.Atoms5.S2N1.RA0399.Part0
public import Solution.Catalog.Atoms5.S2N1.RA0399.Part1

/-!
# The refutation of $399_{1316}$, part 2
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S2N1.RA399

open Cslib.RelationAlgebra

/-- The lemmas of part 2. -/
def lemmas2 : List CycleCode.ChunkLemma :=
  [⟨6, 0o212140020211400120241002120410011330400331130, 0, 1, 2, 2, [0o00102453160,
    0o10102543160, 0o00103542160, 0o10103452160, 0o20002531406, 0o20003421506, 0o30100543260], [0,
    1, 2, 3, 4, 5, 6]⟩,
   ⟨6, 0o211320020423100130413001230320044140400214230, 0, 1, 1, 1, [0o40000542016,
    0o40000245016, 0o50103502461], [0, 0, 1, 2]⟩,
   ⟨6, 0o221320020423100230121001210320044240400211230, 0, 1, 1, 1, [0o40000542016,
    0o40000245016, 0o60003520416], [0, 0, 1, 2]⟩,
   ⟨6, 0o133240010332400440142004410410022330400332130, 0, 1, 2, 2, [0o70002315406,
    0o100000542106], [0, 1, 1]⟩]

/-- The networks of the lemmas of part 2 are well formed and occur in no representation. -/
theorem dead2 : ∀ p ∈ lemmas2.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunk _
    (auts := auts)
    (prev :=
      [lemmas0.map (fun l => (l.n, l.code)),
       lemmas1.map (fun l => (l.n, l.code))])
    (refs :=
      [(1, 5), (1, 3), (1, 4), (0, 0), (0, 1), (1, 15), (1, 19), (1, 95), (0, 7)])
    (imports :=
      [(7, 0o122421010221240220113402210431031130240224420201331320),
       (7, 0o212421020211340120213402120431031130240244420201331320),
       (7, 0o224113020112430210421303130142012210420131330204442220),
       (6, 0o212340020213400120231002120310044440200331120),
       (6, 0o212340020213400120231002120310044440100331110),
       (7, 0o134341010212430420211303120243042120430331330101444410),
       (7, 0o211324020122340110223401220131042210340244440103331310),
       (7, 0o144412010444230330224203320143033210430123330202424420),
       (6, 0o132430010324300440413002230420033130200444220)])
    (CycleCode.dead_cons dead0 <|
      CycleCode.dead_cons dead1 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S2N1.RA399
