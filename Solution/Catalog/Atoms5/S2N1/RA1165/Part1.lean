/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S2N1.RA1165.Base
public import Solution.Catalog.Atoms5.S2N1.RA1165.Part0

/-!
# The refutation of $1165_{1316}$, part 1
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S2N1.RA1165

open Cslib.RelationAlgebra

/-- The lemmas of part 1. -/
def lemmas1 : List CycleCode.ChunkLemma :=
  [⟨5, 0o112100010244000120320002340100013210, 0, 1, 4, 2, [0o00100103254, 0o10100103254], [0,
    1]⟩,
   ⟨5, 0o124400010321000240320003240100031210, 0, 1, 2, 4, [], []⟩,
   ⟨5, 0o134400010421000430420003230100031210, 0, 1, 2, 3, [], []⟩,
   ⟨5, 0o312100040123000110440002230100014310, 0, 1, 2, 3, [0o00200102534, 0o20200324510], [0,
    1]⟩,
   ⟨5, 0o114100010344000140240003320100013310, 0, 1, 4, 2, [0o30300045213, 0o40100102354], [0,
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
      [(6, 0o134220010324100440211003220110023110400211130),
       (6, 0o134220010324100440211003220110023110300211140),
       (6, 0o141230010124400310321001240320023240100431210),
       (6, 0o143130010214100320321004140240013220300411340),
       (6, 0o123230010334100240441004430110023310400411130)])
    (CycleCode.dead_cons dead0 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S2N1.RA1165
