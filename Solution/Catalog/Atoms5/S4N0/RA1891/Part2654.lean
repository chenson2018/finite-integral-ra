/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S4N0.RA1891.Base
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1891
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2428
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2629
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2637
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2639
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2641
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2653

/-!
# The refutation of $1891_{3013}$, part 2654
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S4N0.RA1891

open Cslib.RelationAlgebra

/-- The lemmas of part 2654. -/
def lemmas2654 : List CycleCode.ChunkLemma :=
  [⟨6, 0o134340010433400340413004340430033140400443340, 0, 1, 3, 3, [0o01104321560,
    0o11200452631, 0o20400063254, 0o31400265413, 0o40101043562, 0o51404560231, 0o60204502613], [0,
    1, 2, 3, 4, 5, 6]⟩]

/-- The networks of the lemmas of part 2654 are well formed and occur in no representation. -/
theorem dead2654 : ∀ p ∈ lemmas2654.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunk _
    (auts := auts)
    (prev :=
      [lemmas1891.map (fun l => (l.n, l.code)),
       lemmas2428.map (fun l => (l.n, l.code)),
       lemmas2629.map (fun l => (l.n, l.code)),
       lemmas2637.map (fun l => (l.n, l.code)),
       lemmas2639.map (fun l => (l.n, l.code)),
       lemmas2641.map (fun l => (l.n, l.code)),
       lemmas2653.map (fun l => (l.n, l.code))])
    (refs :=
      [(3, 0), (4, 0), (0, 5), (1, 13), (2, 23), (5, 5), (6, 0)])
    (imports :=
      [(7, 0o344113030314140430331404130443014340330111430403443340),
       (7, 0o334443030143340310314404430133043110140434310103443410),
       (5, 0o114400010434000140430004340100044310),
       (7, 0o443334040134330410134203310144034310430334440104324310),
       (7, 0o431334040434330340411301340344034130440331440104334410),
       (7, 0o133434010133440310431403340443043340330341430104443310),
       (7, 0o143434010441330440334303430444041340320334430104334210)])
    (CycleCode.dead_cons dead1891 <|
      CycleCode.dead_cons dead2428 <|
      CycleCode.dead_cons dead2629 <|
      CycleCode.dead_cons dead2637 <|
      CycleCode.dead_cons dead2639 <|
      CycleCode.dead_cons dead2641 <|
      CycleCode.dead_cons dead2653 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S4N0.RA1891
