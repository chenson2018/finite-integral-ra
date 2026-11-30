/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S4N0.RA1864.Base
public import Solution.Catalog.Atoms5.S4N0.RA1864.Part0
public import Solution.Catalog.Atoms5.S4N0.RA1864.Part1
public import Solution.Catalog.Atoms5.S4N0.RA1864.Part2
public import Solution.Catalog.Atoms5.S4N0.RA1864.Part3
public import Solution.Catalog.Atoms5.S4N0.RA1864.Part4

/-!
# The refutation of $1864_{3013}$, part 5
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S4N0.RA1864

open Cslib.RelationAlgebra

/-- The lemmas of part 5. -/
def lemmas5 : List CycleCode.ChunkLemma :=
  [⟨6, 0o111130010112100110431001140420012340100311210, 0, 1, 1, 1, [0o00300006430,
    0o10200003641, 0o11200052641, 0o20200514630, 0o00300006542, 0o11100042563, 0o30500651234,
    0o40300326504, 0o13100053462, 0o10200045620, 0o30100542360], [0, 0, 0, 1, 1, 1, 2, 3, 4, 5, 6,
    7, 2, 0, 0, 0, 8, 3, 9, 10]⟩,
   ⟨6, 0o331110030342100330111001410110012110300111130, 0, 1, 2, 3, [0o54400061302,
    0o15100023165, 0o15100025163, 0o60200214653, 0o70200124653], [0, 1, 2, 3, 4]⟩,
   ⟨6, 0o141110010322300430213001220310012130100133110, 0, 1, 3, 4, [0o15100052061,
    0o100300506421], [0, 1]⟩,
   ⟨6, 0o324410030311100230124004110310041230100114110, 0, 1, 4, 3, [0o70300406521], [0]⟩,
   ⟨6, 0o213140020314100130211003120110014110300411130, 0, 1, 3, 4, [0o61100354061], [0]⟩,
   ⟨6, 0o413110040311100130214003120410011140300114130, 0, 1, 3, 4, [0o61100532061,
    0o110100345062], [0, 1]⟩]

/-- The networks of the lemmas of part 5 are well formed and occur in no representation. -/
theorem dead5 : ∀ p ∈ lemmas5.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunk _
    (auts := auts)
    (prev :=
      [lemmas0.map (fun l => (l.n, l.code)),
       lemmas1.map (fun l => (l.n, l.code)),
       lemmas2.map (fun l => (l.n, l.code)),
       lemmas3.map (fun l => (l.n, l.code)),
       lemmas4.map (fun l => (l.n, l.code))])
    (refs :=
      [(4, 0), (1, 0), (2, 10), (2, 9), (2, 11), (3, 2), (2, 12), (2, 13), (2, 14), (0, 6)])
    (imports :=
      [(4, 0o111000010110000110100001110), (5, 0o111100010113000110310001130200013120),
       (6, 0o112130010213100120411002140110013110100311110),
       (6, 0o111230010111100110432001140410021340100312110),
       (6, 0o421110040112100210413001140310012130100113110),
       (5, 0o413100040141000110110003410100011110),
       (6, 0o141110010231100420133001310440011340300113430),
       (6, 0o123110010411100240333003130440011340300113430),
       (6, 0o111110010331100130244001320220011420300114230),
       (6, 0o314120030412100140113004110310012130400213140)])
    (CycleCode.dead_cons dead0 <|
      CycleCode.dead_cons dead1 <|
      CycleCode.dead_cons dead2 <|
      CycleCode.dead_cons dead3 <|
      CycleCode.dead_cons dead4 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S4N0.RA1864
