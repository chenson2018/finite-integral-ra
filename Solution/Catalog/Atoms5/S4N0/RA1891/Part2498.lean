/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S4N0.RA1891.Base
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1891
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2175
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2231
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2296
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2490
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2497

/-!
# The refutation of $1891_{3013}$, part 2498
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S4N0.RA1891

open Cslib.RelationAlgebra

/-- The lemmas of part 2498. -/
def lemmas2498 : List CycleCode.ChunkLemma :=
  [⟨5, 0o114400010334000130430004340100044310, 0, 1, 3, 3, [0o01400052310, 0o11300345210,
    0o20500542301, 0o11300245301, 0o20500543210, 0o30500513240, 0o40100321054, 0o51100013254], [0,
    0, 1, 2, 3, 4, 5, 6, 7]⟩]

/-- The networks of the lemmas of part 2498 are well formed and occur in no representation. -/
theorem dead2498 : ∀ p ∈ lemmas2498.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunk _
    (auts := auts)
    (prev :=
      [lemmas1891.map (fun l => (l.n, l.code)),
       lemmas2175.map (fun l => (l.n, l.code)),
       lemmas2231.map (fun l => (l.n, l.code)),
       lemmas2296.map (fun l => (l.n, l.code)),
       lemmas2490.map (fun l => (l.n, l.code)),
       lemmas2497.map (fun l => (l.n, l.code))])
    (refs :=
      [(0, 5), (1, 0), (2, 22), (3, 0), (4, 0), (5, 0)])
    (imports :=
      [(5, 0o114400010434000140430004340100044310),
       (6, 0o134430010413300340144004110340043430100334410),
       (6, 0o414330040114400110334004130430034340100344310),
       (6, 0o344130030344100430314004430130014110400314340),
       (6, 0o334410030434100340134004310340044330300114430),
       (6, 0o134430010434300340431004340310044330300331130)])
    (CycleCode.dead_cons dead1891 <|
      CycleCode.dead_cons dead2175 <|
      CycleCode.dead_cons dead2231 <|
      CycleCode.dead_cons dead2296 <|
      CycleCode.dead_cons dead2490 <|
      CycleCode.dead_cons dead2497 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S4N0.RA1891
