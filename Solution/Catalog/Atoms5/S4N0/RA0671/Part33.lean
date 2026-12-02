/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S4N0.RA0671.Base
public import Solution.Catalog.Atoms5.S4N0.RA0671.Part29
public import Solution.Catalog.Atoms5.S4N0.RA0671.Part30
public import Solution.Catalog.Atoms5.S4N0.RA0671.Part32

/-!
# The refutation of $671_{3013}$, part 33
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S4N0.RA671

open Cslib.RelationAlgebra

/-- The lemmas of part 33. -/
def lemmas33 : List CycleCode.ChunkLemma :=
  [⟨5, 0o111100010124000110410001240100014110, 0, 1, 4, 3, [0o00000403215, 0o10000032415,
    0o20000032415, 0o01300405213, 0o30400450213, 0o40400450213], [0, 1, 2, 3, 4, 5]⟩,
   ⟨5, 0o211100020124000110410001240100014110, 0, 1, 4, 3, [0o41000430215, 0o50400053214,
    0o21400052413, 0o60400053214, 0o51300035214], [0, 1, 2, 3, 4]⟩,
   ⟨5, 0o112400010131000110410002340100041110, 0, 1, 4, 3, [0o70300005413, 0o101200004513,
    0o110000024315, 0o120500502314], [0, 1, 2, 3]⟩,
   ⟨5, 0o312100030124000110410002240100014110, 0, 1, 4, 3, [0o121000302415, 0o130300005431,
    0o140400253140, 0o111300025413, 0o150100213054], [0, 1, 2, 3, 4]⟩]

/-- The networks of the lemmas of part 33 are well formed and occur in no representation. -/
theorem dead33 : ∀ p ∈ lemmas33.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunk _
    (auts := auts)
    (prev :=
      [lemmas29.map (fun l => (l.n, l.code)),
       lemmas30.map (fun l => (l.n, l.code)),
       lemmas32.map (fun l => (l.n, l.code))])
    (refs :=
      [(2, 0), (2, 1), (2, 3), (2, 2), (2, 4), (2, 6), (2, 5), (0, 4), (0, 2), (2, 7), (2, 8),
       (1, 2), (2, 10), (2, 9)])
    (imports :=
      [(6, 0o111110010411400140122001110410011240300142130),
       (6, 0o411140040112200110141001110120012410300421230),
       (6, 0o411140040112200110141001110130012410300421330),
       (6, 0o211110020413300140114001110410013140200134120),
       (6, 0o311110030413300140114001110410013140200134120),
       (6, 0o441110040213300420122001110410013240100132110),
       (6, 0o441110040313200430122001110410013240100122110),
       (5, 0o441100040231000420210001320300011130), (5, 0o441100040231000420210001320200011120),
       (6, 0o141140010114100410122001110320014230300412230),
       (6, 0o412330040111400110141002110310031430200341120), (4, 0o223000020320000230200003220),
       (6, 0o114110010233400120234004320210013320100144110),
       (6, 0o411110040213200120433001140410013340200123120)])
    (CycleCode.dead_cons dead29 <|
      CycleCode.dead_cons dead30 <|
      CycleCode.dead_cons dead32 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S4N0.RA671
