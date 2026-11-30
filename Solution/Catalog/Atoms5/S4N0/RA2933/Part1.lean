/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S4N0.RA2933.Base
public import Solution.Catalog.Atoms5.S4N0.RA2933.Part0

/-!
# The refutation of $2933_{3013}$, part 1
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S4N0.RA2933

open Cslib.RelationAlgebra

/-- The lemmas of part 1. -/
def lemmas1 : List CycleCode.ChunkLemma :=
  [⟨5, 0o414300040132000110420004340100032210, 0, 1, 4, 4, [], []⟩,
   ⟨5, 0o414300040441000140430004440400031340, 0, 1, 1, 3, [0o00000304215, 0o10000304215], [0,
    1]⟩,
   ⟨5, 0o414400040144000110440004440100044410, 0, 1, 2, 4, [], []⟩,
   ⟨5, 0o414400040144000110440004440300044430, 0, 1, 2, 4, [], []⟩,
   ⟨5, 0o334400030144000310440004440100044410, 0, 1, 2, 4, [0o20000013245], [0]⟩,
   ⟨5, 0o344400030444000440330004430100044310, 0, 1, 3, 4, [0o30400251043, 0o30400251034,
    0o40500521043], [0, 1, 2]⟩,
   ⟨5, 0o414200040142000110420004440100022210, 0, 1, 4, 4, [], []⟩,
   ⟨5, 0o213400020143000110420003440100043210, 0, 1, 4, 4, [], []⟩,
   ⟨5, 0o414200040142000110420004440300022230, 0, 1, 4, 4, [], []⟩,
   ⟨5, 0o413400040123000110420003240100043210, 0, 1, 4, 4, [], []⟩,
   ⟨5, 0o412400040124000110420002240100044210, 0, 1, 4, 4, [], []⟩]

/-- The networks of the lemmas of part 1 are well formed and occur in no representation. -/
theorem dead1 : ∀ p ∈ lemmas1.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunk _
    (auts := auts)
    (prev :=
      [lemmas0.map (fun l => (l.n, l.code))])
    (refs :=
      [(0, 0), (0, 1), (0, 14), (0, 18), (0, 19)])
    (imports :=
      [(6, 0o144420010334100430142004310420044440300212230),
       (6, 0o144440010334100430144004310440044440300414430),
       (6, 0o144420010444400440133004410330044330100243310),
       (6, 0o133440010434100340144003310440044440300414430),
       (6, 0o143440010334400430144003310440044440300444430)])
    (CycleCode.dead_cons dead0 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S4N0.RA2933
