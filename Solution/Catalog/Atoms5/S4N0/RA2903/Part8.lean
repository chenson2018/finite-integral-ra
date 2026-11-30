/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S4N0.RA2903.Base
public import Solution.Catalog.Atoms5.S4N0.RA2903.Part1
public import Solution.Catalog.Atoms5.S4N0.RA2903.Part3
public import Solution.Catalog.Atoms5.S4N0.RA2903.Part5
public import Solution.Catalog.Atoms5.S4N0.RA2903.Part6
public import Solution.Catalog.Atoms5.S4N0.RA2903.Part7

/-!
# The refutation of $2903_{3013}$, part 8
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S4N0.RA2903

open Cslib.RelationAlgebra

/-- The lemmas of part 8. -/
def lemmas8 : List CycleCode.ChunkLemma :=
  [⟨6, 0o242310020344100430241002420310034430100111110, 0, 1, 4, 4, [0o00300006032,
    0o00300006052, 0o10300036215, 0o20100041560, 0o30300006413, 0o40100053160, 0o00300006054,
    0o02100004360, 0o10300046512, 0o50100035160, 0o20100031260, 0o40100024160, 0o50100042160], [0,
    0, 0, 0, 0, 0, 0, 1, 2, 3, 1, 4, 1, 5, 1, 6, 7, 7, 8, 9, 6, 5, 6, 7, 10, 11, 11, 6, 12, 4]⟩]

/-- The networks of the lemmas of part 8 are well formed and occur in no representation. -/
theorem dead8 : ∀ p ∈ lemmas8.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunk _
    (auts := auts)
    (prev :=
      [lemmas1.map (fun l => (l.n, l.code)),
       lemmas3.map (fun l => (l.n, l.code)),
       lemmas5.map (fun l => (l.n, l.code)),
       lemmas6.map (fun l => (l.n, l.code)),
       lemmas7.map (fun l => (l.n, l.code))])
    (refs :=
      [(4, 0), (2, 0), (3, 0), (1, 0), (0, 0), (3, 1)])
    (imports :=
      [(4, 0o411000040110000110200001120), (6, 0o141110010324400430142001210320014430300142230),
       (5, 0o421100040341000230410001440400011140), (5, 0o411100040343000130430001440400013340),
       (5, 0o434100040441000340410004440400011140), (5, 0o441100040341000430410001440400011140)])
    (CycleCode.dead_cons dead1 <|
      CycleCode.dead_cons dead3 <|
      CycleCode.dead_cons dead5 <|
      CycleCode.dead_cons dead6 <|
      CycleCode.dead_cons dead7 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S4N0.RA2903
