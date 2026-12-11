/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S4N0.RA1891.Base
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1891
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2388
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2424
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2498
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2576
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2587
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2613
public import Solution.Theory.Chunks9

/-!
# The refutation of $1891_{3013}$, part 2621
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S4N0.RA1891

open Cslib.RelationAlgebra

/-- The lemmas of part 2621. -/
def lemmas2621 : List CycleCode.ChunkLemma :=
  [⟨8, 0o434313340314144330442144140323134430222112220343413230134412410, 0, 1, 3, 4,
    [0x01300068210, 0x11400083564, 0x21300078210, 0x31200027801, 0x10200062810, 0x11300078210,
    0x30200026810, 0x01400086415, 0x20200062810], [0, 0, 1, 0, 2, 3, 2, 4, 2, 1, 2, 4, 2, 5, 6, 5,
    7, 8, 5]⟩,
   ⟨8, 0o344113330134241410122134310434414240433122340433414340131343310, 0, 1, 4, 3,
    [0x00200032801, 0x20100001684, 0x31400083201, 0x00100016083, 0x30300038406], [0, 0, 1, 0, 0,
    0, 2, 3, 4]⟩,
   ⟨8, 0o334433430414214340414434140233344120132324310143143310144332410, 0, 1, 4, 4,
    [0x10400087510, 0x41504816375, 0x20100016085, 0x30200016835, 0x51174312085, 0x20300068153,
    0x01300058316, 0x60160153487, 0x20100012085], [0, 1, 2, 3, 0, 4, 0, 4, 2, 5, 3, 0, 1, 2, 6, 7,
    6, 8, 8, 3, 8, 8, 8, 5, 3]⟩]

/-- The networks of the lemmas of part 2621 are well formed and occur in no representation. -/
theorem dead2621 : ∀ p ∈ lemmas2621.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunkW _
    (auts := auts)
    (prev :=
      [lemmas1891.map (fun l => (l.n, l.code)),
       lemmas2388.map (fun l => (l.n, l.code)),
       lemmas2424.map (fun l => (l.n, l.code)),
       lemmas2498.map (fun l => (l.n, l.code)),
       lemmas2576.map (fun l => (l.n, l.code)),
       lemmas2587.map (fun l => (l.n, l.code)),
       lemmas2613.map (fun l => (l.n, l.code))])
    (refs :=
      [(4, 6), (3, 0), (0, 5), (6, 4), (2, 21), (1, 0), (5, 6)])
    (imports :=
      [(5, 0o413300040134000110430003340100034310), (5, 0o114400010334000130430004340100044310),
       (5, 0o114400010434000140430004340100044310), (5, 0o143400010344000430430003440100044310),
       (8, 0o431323440141233310323411430144331210343223430313344430443133140),
       (8, 0o334434430244433320412314440113344110313342130344333130143133410),
       (8, 0o414411340132344110433434340143342310214133420441443140134334410)])
    (CycleCode.dead_cons dead1891 <|
      CycleCode.dead_cons dead2388 <|
      CycleCode.dead_cons dead2424 <|
      CycleCode.dead_cons dead2498 <|
      CycleCode.dead_cons dead2576 <|
      CycleCode.dead_cons dead2587 <|
      CycleCode.dead_cons dead2613 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S4N0.RA1891
