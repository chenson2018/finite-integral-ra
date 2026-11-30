/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S2N1.RA0732.Base
public import Solution.Catalog.Atoms5.S2N1.RA0732.Part0
public import Solution.Catalog.Atoms5.S2N1.RA0732.Part1
public import Solution.Catalog.Atoms5.S2N1.RA0732.Part2

/-!
# The refutation of $732_{1316}$, part 3
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S2N1.RA732

open Cslib.RelationAlgebra

/-- The lemmas of part 3. -/
def lemmas3 : List CycleCode.ChunkLemma :=
  [⟨6, 0o432410030424200430243002220430033330100124410, 0, 1, 3, 4, [0o00000524036], [0]⟩,
   ⟨6, 0o331330040233200420224001420320044240400423230, 0, 1, 2, 1, [0o10100403265,
    0o20500642351, 0o30200234651, 0o40000230156, 0o50300416352, 0o60000430156, 0o70300416352], [0,
    1, 2, 3, 4, 5, 6]⟩,
   ⟨6, 0o432140030424100430244002220440013330100313310, 0, 1, 4, 4, [0o100200542601,
    0o110500643521], [0, 1]⟩]

/-- The networks of the lemmas of part 3 are well formed and occur in no representation. -/
theorem dead3 : ∀ p ∈ lemmas3.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunk _
    (auts := auts)
    (prev :=
      [lemmas0.map (fun l => (l.n, l.code)),
       lemmas1.map (fun l => (l.n, l.code)),
       lemmas2.map (fun l => (l.n, l.code))])
    (refs :=
      [(2, 1), (0, 14), (1, 9), (0, 13), (2, 6), (0, 16), (0, 15), (1, 10), (2, 0), (2, 9)])
    (imports :=
      [(6, 0o241330020232300320243001420430042330300444440),
       (6, 0o223240020322400240244004220210022320100333110),
       (6, 0o331110040324300440213001220420013130300144240),
       (6, 0o244130020214200320443003130210013320300424140),
       (6, 0o223140020424400230342004240410013330100332110),
       (6, 0o322430040124400210323002240420033230100434210),
       (6, 0o223440020424400230342004240410033330100332110),
       (6, 0o342430040124400310323002240420033230100434210),
       (6, 0o421410030221400220344001240340031340100133310),
       (6, 0o444440030432400330424003430210032220400333130)])
    (CycleCode.dead_cons dead0 <|
      CycleCode.dead_cons dead1 <|
      CycleCode.dead_cons dead2 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S2N1.RA732
