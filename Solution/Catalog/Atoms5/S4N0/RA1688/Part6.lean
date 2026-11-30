/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S4N0.RA1688.Base
public import Solution.Catalog.Atoms5.S4N0.RA1688.Part2
public import Solution.Catalog.Atoms5.S4N0.RA1688.Part3

/-!
# The refutation of $1688_{3013}$, part 6
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S4N0.RA1688

open Cslib.RelationAlgebra

/-- The lemmas of part 6. -/
def lemmas6 : List CycleCode.ChunkLemma :=
  [⟨6, 0o321440030214400220321001130320044230100441210, 0, 1, 2, 4, [0o00400562304,
    0o10100214063, 0o20300006153, 0o20300006143, 0o30200005643], [0, 1, 2, 3, 4]⟩]

/-- The networks of the lemmas of part 6 are well formed and occur in no representation. -/
theorem dead6 : ∀ p ∈ lemmas6.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunk _
    (auts := auts)
    (prev :=
      [lemmas2.map (fun l => (l.n, l.code)),
       lemmas3.map (fun l => (l.n, l.code))])
    (refs :=
      [(1, 1), (1, 2), (0, 1), (0, 0)])
    (imports :=
      [(6, 0o112430010412100140321002130120042210400311240),
       (6, 0o312430030414200140412002140210044120400322140), (4, 0o424000040420000240200004220),
       (4, 0o232000020240000320200002420)])
    (CycleCode.dead_cons dead2 <|
      CycleCode.dead_cons dead3 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S4N0.RA1688
