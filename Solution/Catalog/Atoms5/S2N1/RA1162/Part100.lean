/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S2N1.RA1162.Base
public import Solution.Catalog.Atoms5.S2N1.RA1162.Part36
public import Solution.Catalog.Atoms5.S2N1.RA1162.Part63
public import Solution.Catalog.Atoms5.S2N1.RA1162.Part69
public import Solution.Catalog.Atoms5.S2N1.RA1162.Part81
public import Solution.Catalog.Atoms5.S2N1.RA1162.Part82
public import Solution.Catalog.Atoms5.S2N1.RA1162.Part95
public import Solution.Catalog.Atoms5.S2N1.RA1162.Part97
public import Solution.Catalog.Atoms5.S2N1.RA1162.Part98

/-!
# The refutation of $1162_{1316}$, part 100
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S2N1.RA1162

open Cslib.RelationAlgebra

/-- The lemmas of part 100. -/
def lemmas100 : List CycleCode.ChunkLemma :=
  [⟨7, 0o232224020413230430121302110341024240310221340203441120, 0, 1, 2, 2, [0o00300007651,
    0o10300007651, 0o20300007105, 0o30006125437, 0o41100521376, 0o00300007561], [0, 1, 0, 2, 3, 4,
    5]⟩,
   ⟨7, 0o112243010332420140422302430221022220120332210404241230, 0, 1, 1, 1, [0o50300307261,
    0o61000254607, 0o70000231067, 0o101102350176], [0, 1, 0, 2, 3, 2]⟩,
   ⟨7, 0o112243010432230130324202440221022220120323210404421230, 0, 1, 1, 1, [0o61000245607,
    0o50300307261, 0o70000231067, 0o101102340176], [0, 1, 2, 2, 3, 2]⟩,
   ⟨6, 0o222420020322100240334002240130032410200213420, 0, 1, 2, 2, [0o10300006542,
    0o00100004061, 0o20300006051, 0o110401462053, 0o120001235046, 0o40000130256], [0, 1, 2, 2, 3,
    1, 0, 1, 4, 2, 5, 1, 1, 2]⟩]

/-- The networks of the lemmas of part 100 are well formed and occur in no representation. -/
theorem dead100 : ∀ p ∈ lemmas100.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunk _
    (auts := auts)
    (prev :=
      [lemmas36.map (fun l => (l.n, l.code)),
       lemmas63.map (fun l => (l.n, l.code)),
       lemmas69.map (fun l => (l.n, l.code)),
       lemmas81.map (fun l => (l.n, l.code)),
       lemmas82.map (fun l => (l.n, l.code)),
       lemmas95.map (fun l => (l.n, l.code)),
       lemmas97.map (fun l => (l.n, l.code)),
       lemmas98.map (fun l => (l.n, l.code))])
    (refs :=
      [(2, 1), (0, 0), (3, 0), (7, 26), (6, 37), (5, 29), (1, 9), (7, 14), (4, 37), (5, 33),
       (7, 29)])
    (imports :=
      [(4, 0o122000010220000220200002220), (4, 0o222000020220000220200002220),
       (4, 0o222000020220000220400002230),
       (7, 0o222321020421320230424202230414041230140243110201223320),
       (6, 0o421320030432200230422001430220042220300222240),
       (6, 0o142220010124300310421002230210023220400241130),
       (6, 0o222240020412300230143002110410022330100344110),
       (6, 0o212240020212300120431002130410022430200341120),
       (7, 0o222132020312420240234102120413012430140433110102214310),
       (7, 0o221234020421230230224101220324021240230423220203413420),
       (7, 0o143222010423220330244204220221024320120223210402221230)])
    (CycleCode.dead_cons dead36 <|
      CycleCode.dead_cons dead63 <|
      CycleCode.dead_cons dead69 <|
      CycleCode.dead_cons dead81 <|
      CycleCode.dead_cons dead82 <|
      CycleCode.dead_cons dead95 <|
      CycleCode.dead_cons dead97 <|
      CycleCode.dead_cons dead98 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S2N1.RA1162
