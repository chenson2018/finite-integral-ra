/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S4N0.RA1891.Base
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1303
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1517
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2543
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2546
public import Solution.Theory.Chunks9

/-!
# The refutation of $1891_{3013}$, part 2547
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S4N0.RA1891

open Cslib.RelationAlgebra

/-- The lemmas of part 2547. -/
def lemmas2547 : List CycleCode.ChunkLemma :=
  [⟨8, 0o324343130134443210212214320433134140313442330113423110413113140, 0, 1, 1, 4,
    [0x00517835604, 0x11658643107, 0x20300748205, 0x20300728405, 0x30785637104], [0, 1, 2, 2, 3,
    3, 4, 3, 3]⟩]

/-- The networks of the lemmas of part 2547 are well formed and occur in no representation. -/
theorem dead2547 : ∀ p ∈ lemmas2547.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunkW _
    (auts := auts)
    (prev :=
      [lemmas1303.map (fun l => (l.n, l.code)),
       lemmas1517.map (fun l => (l.n, l.code)),
       lemmas2543.map (fun l => (l.n, l.code)),
       lemmas2546.map (fun l => (l.n, l.code))])
    (refs :=
      [(3, 0), (1, 15), (0, 15), (2, 3)])
    (imports :=
      [(8, 0o341244330432314440121131310143422210112431410334113130134342310),
       (8, 0o212121220144313110433442440341314330144233410341141430123434410),
       (6, 0o434120040431200340312004330120011110100222210),
       (8, 0o211341420112212110434331140313432330314424130431133140142344310)])
    (CycleCode.dead_cons dead1303 <|
      CycleCode.dead_cons dead1517 <|
      CycleCode.dead_cons dead2543 <|
      CycleCode.dead_cons dead2546 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S4N0.RA1891
