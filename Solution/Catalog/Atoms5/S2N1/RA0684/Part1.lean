/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S2N1.RA0684.Base
public import Solution.Catalog.Atoms5.S2N1.RA0684.Part0

/-!
# The refutation of $684_{1316}$, part 1
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S2N1.RA684

open Cslib.RelationAlgebra

/-- The lemmas of part 1. -/
def lemmas1 : List CycleCode.ChunkLemma :=
  [⟨5, 0o222200020134000210110002410100023110, 0, 1, 1, 3, [0o00000340215], [0]⟩,
   ⟨5, 0o122200010234000220110002410100023110, 0, 1, 1, 4, [0o10100340251], [0]⟩,
   ⟨5, 0o211100020234000120110001410100013110, 0, 1, 1, 4, [0o20100304251], [0]⟩,
   ⟨5, 0o112100010123000110310002240300014140, 0, 1, 1, 1, [0o30000034215, 0o40100132450], [0,
    1]⟩]

/-- The networks of the lemmas of part 1 are well formed and occur in no representation. -/
theorem dead1 : ∀ p ∈ lemmas1.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunk _
    (auts := auts)
    (prev :=
      [lemmas0.map (fun l => (l.n, l.code))])
    (refs :=
      [(0, 0), (0, 1), (0, 2), (0, 3), (0, 4)])
    (imports :=
      [(6, 0o241330020222200320111001210110042110400421130),
       (6, 0o142330010222200320111002210110042110400421130),
       (6, 0o422330030111100210111002110110041110400411130),
       (6, 0o411410030112400110123001110310032240100134110),
       (6, 0o242130020112300310141002110310012340100441110)])
    (CycleCode.dead_cons dead0 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S2N1.RA684
