/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S4N0.RA2739.Base
public import Solution.Catalog.Atoms5.S4N0.RA2739.Part64

/-!
# The refutation of $2739_{3013}$, part 65
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S4N0.RA2739

open Cslib.RelationAlgebra

/-- The lemmas of part 65. -/
def lemmas65 : List CycleCode.ChunkLemma :=
  [⟨4, 0o233000020330000330200003320, 0, 1, 3, 4, [0o00100010342, 0o00100010243], [0, 1]⟩,
   ⟨4, 0o411000040110000110300001130, 0, 1, 1, 2, [0o10200013420, 0o10200012430], [0, 1]⟩,
   ⟨4, 0o411000040110000110400001140, 0, 1, 1, 2, [0o20200013420, 0o20200012430], [0, 1]⟩,
   ⟨4, 0o243000020430000440200003320, 0, 1, 3, 3, [0o30000010324, 0o30000010234], [0, 1]⟩,
   ⟨4, 0o244000020440000440200004420, 0, 1, 3, 4, [0o40000010324, 0o40000010234], [0, 1]⟩,
   ⟨4, 0o234000020430000340200004320, 0, 1, 3, 3, [0o50000010324, 0o50000001234], [0, 1]⟩,
   ⟨4, 0o311000030110000110300001130, 0, 1, 1, 2, [0o60300014320, 0o70300014320], [0, 1]⟩]

/-- The networks of the lemmas of part 65 are well formed and occur in no representation. -/
theorem dead65 : ∀ p ∈ lemmas65.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunk _
    (auts := auts)
    (prev :=
      [lemmas64.map (fun l => (l.n, l.code))])
    (refs :=
      [(0, 0), (0, 10), (0, 11), (0, 12), (0, 14), (0, 17), (0, 18), (0, 19)])
    (imports :=
      [(5, 0o234300020333000330220004320100033210), (5, 0o121300010441000240310001430100031110),
       (5, 0o121400010441000240310001430100041110), (5, 0o244300020333000430220004320100033210),
       (5, 0o244400020443000440220004420100043210), (5, 0o234300020433000340220004320100033210),
       (5, 0o211300020331000130310001330100031110), (5, 0o211300020441000140310001430100031110)])
    (CycleCode.dead_cons dead64 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S4N0.RA2739
