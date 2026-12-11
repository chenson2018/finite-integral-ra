/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S4N0.RA1891.Base
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2505
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2550
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2555

/-!
# The refutation of $1891_{3013}$, part 2556
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S4N0.RA1891

open Cslib.RelationAlgebra

/-- The lemmas of part 2556. -/
def lemmas2556 : List CycleCode.ChunkLemma :=
  [⟨6, 0o334130030143400310344004430130013410300344330, 0, 1, 4, 1, [0o01302506413,
    0o11301236405, 0o20400264513], [0, 1, 2]⟩]

/-- The networks of the lemmas of part 2556 are well formed and occur in no representation. -/
theorem dead2556 : ∀ p ∈ lemmas2556.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunk _
    (auts := auts)
    (prev :=
      [lemmas2505.map (fun l => (l.n, l.code)),
       lemmas2550.map (fun l => (l.n, l.code)),
       lemmas2555.map (fun l => (l.n, l.code))])
    (refs :=
      [(1, 0), (0, 3), (2, 0)])
    (imports :=
      [(7, 0o344314030434140440334304330411034340410114140304431130),
       (7, 0o131441010443430340213401420134043110340443330401344440),
       (7, 0o344334030444130440231104420331034330130311310404311340)])
    (CycleCode.dead_cons dead2505 <|
      CycleCode.dead_cons dead2550 <|
      CycleCode.dead_cons dead2555 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S4N0.RA1891
