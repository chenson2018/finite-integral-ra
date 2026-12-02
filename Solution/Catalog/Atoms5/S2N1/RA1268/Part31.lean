/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S2N1.RA1268.Base
public import Solution.Catalog.Atoms5.S2N1.RA1268.Part18
public import Solution.Catalog.Atoms5.S2N1.RA1268.Part30

/-!
# The refutation of $1268_{1316}$, part 31
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S2N1.RA1268

open Cslib.RelationAlgebra

/-- The lemmas of part 31. -/
def lemmas31 : List CycleCode.ChunkLemma :=
  [⟨5, 0o224100020223000220230003220400014430, 0, 1, 2, 2, [0o00300005321, 0o10000132405,
    0o10000123405], [0, 0, 1, 2]⟩,
   ⟨5, 0o242300020223000320210002220400044130, 0, 1, 2, 2, [0o20400152304, 0o00300005431,
    0o30500512340], [0, 1, 2]⟩]

/-- The networks of the lemmas of part 31 are well formed and occur in no representation. -/
theorem dead31 : ∀ p ∈ lemmas31.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunk _
    (auts := auts)
    (prev :=
      [lemmas18.map (fun l => (l.n, l.code)),
       lemmas30.map (fun l => (l.n, l.code))])
    (refs :=
      [(0, 0), (1, 0), (1, 3), (1, 2)])
    (imports :=
      [(4, 0o222000020220000220200002220), (6, 0o223420020223400220232004220130034410200232420),
       (6, 0o222420020422300230213002220320032140400244230),
       (6, 0o232320020222400420231002220230042420300231440)])
    (CycleCode.dead_cons dead18 <|
      CycleCode.dead_cons dead30 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S2N1.RA1268
