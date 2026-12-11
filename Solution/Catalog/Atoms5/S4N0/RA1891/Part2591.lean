/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S4N0.RA1891.Base
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part988
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2364
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2504
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2518
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2582
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2589
public import Solution.Theory.Chunks9

/-!
# The refutation of $1891_{3013}$, part 2591
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S4N0.RA1891

open Cslib.RelationAlgebra

/-- The lemmas of part 2591. -/
def lemmas2591 : List CycleCode.ChunkLemma :=
  [⟨8, 0o144314210314423430344144130342434430113144410234212120223443320, 0, 1, 4, 4,
    [0x00465084132, 0x11364508123, 0x20162173485, 0x31658104623, 0x40785136402, 0x50254106823],
    [0, 1, 2, 3, 4, 5]⟩]

/-- The networks of the lemmas of part 2591 are well formed and occur in no representation. -/
theorem dead2591 : ∀ p ∈ lemmas2591.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunkW _
    (auts := auts)
    (prev :=
      [lemmas988.map (fun l => (l.n, l.code)),
       lemmas2364.map (fun l => (l.n, l.code)),
       lemmas2504.map (fun l => (l.n, l.code)),
       lemmas2518.map (fun l => (l.n, l.code)),
       lemmas2582.map (fun l => (l.n, l.code)),
       lemmas2589.map (fun l => (l.n, l.code))])
    (refs :=
      [(3, 6), (1, 16), (0, 18), (5, 12), (4, 25), (2, 0)])
    (imports :=
      [(8, 0o334124430413144340442334140143113410234212420124433310144314210),
       (8, 0o144123310432234440311334330324412130314221230213334120134344110),
       (8, 0o421414340211414220412411140342441130334142430234142320134144310),
       (8, 0o113443310332131130222213320344442230134412410333324330131144310),
       (8, 0o241124420143344410122221410433113240134232310444423340344214430),
       (8, 0o314314430241243120224214420343331230144124410434423440143134310)])
    (CycleCode.dead_cons dead988 <|
      CycleCode.dead_cons dead2364 <|
      CycleCode.dead_cons dead2504 <|
      CycleCode.dead_cons dead2518 <|
      CycleCode.dead_cons dead2582 <|
      CycleCode.dead_cons dead2589 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S4N0.RA1891
