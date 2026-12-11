/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S4N0.RA1891.Base
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2154
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2269
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2533
public import Solution.Theory.Chunks9

/-!
# The refutation of $1891_{3013}$, part 2534
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S4N0.RA1891

open Cslib.RelationAlgebra

/-- The lemmas of part 2534. -/
def lemmas2534 : List CycleCode.ChunkLemma :=
  [⟨8, 0o144411310421324440131434210333441330241131320231243420134341310, 0, 1, 4, 4,
    [0x01124017583, 0x10003571248, 0x20102714583, 0x30270152834, 0x41117302584], [0, 1, 2, 3, 4]⟩]

/-- The networks of the lemmas of part 2534 are well formed and occur in no representation. -/
theorem dead2534 : ∀ p ∈ lemmas2534.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunkW _
    (auts := auts)
    (prev :=
      [lemmas2154.map (fun l => (l.n, l.code)),
       lemmas2269.map (fun l => (l.n, l.code)),
       lemmas2533.map (fun l => (l.n, l.code))])
    (refs :=
      [(2, 0), (1, 21), (2, 1), (0, 0), (1, 8)])
    (imports :=
      [(8, 0o442111240343114430144312410133313410333114330441133340224133420),
       (8, 0o133134410344232330441133440114414410234321120314314330342344130),
       (8, 0o331434130123142310144441210344443430113314410334444130212443320),
       (8, 0o314144430133414110424434340113113210423444140234143220344313330),
       (8, 0o131233410341333330124241410443321240134334410413323340443434140)])
    (CycleCode.dead_cons dead2154 <|
      CycleCode.dead_cons dead2269 <|
      CycleCode.dead_cons dead2533 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S4N0.RA1891
