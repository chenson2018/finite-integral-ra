/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S4N0.RA1891.Base
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2610
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2631
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2656
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2657
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2658
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2659
public import Solution.Theory.Chunks9

/-!
# The refutation of $1891_{3013}$, part 2660
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S4N0.RA1891

open Cslib.RelationAlgebra

/-- The lemmas of part 2660. -/
def lemmas2660 : List CycleCode.ChunkLemma :=
  [⟨8, 0o243441320434413440323433330344444230311443430111144110333341130, 0, 1, 4, 1,
    [0x00253024861, 0x11002354168, 0x20130527684, 0x31137652084, 0x41300008420, 0x40300008502,
    0x51467581402, 0x61052163048, 0x71251764820, 0x80013562048, 0x41200004830], [0, 1, 2, 3, 4, 5,
    4, 4, 6, 7, 8, 9, 10, 10]⟩,
   ⟨8, 0o134443310334144330443444340311144430333413130443441340234413420, 0, 1, 2, 4,
    [0x90456387420, 0xa0504853621, 0x40100001483, 0xb0658437162, 0xc1785734162, 0xd0678314562,
    0xe1351478326], [0, 1, 2, 2, 3, 4, 5, 6, 2]⟩]

/-- The networks of the lemmas of part 2660 are well formed and occur in no representation. -/
theorem dead2660 : ∀ p ∈ lemmas2660.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunkW _
    (auts := auts)
    (prev :=
      [lemmas2610.map (fun l => (l.n, l.code)),
       lemmas2631.map (fun l => (l.n, l.code)),
       lemmas2656.map (fun l => (l.n, l.code)),
       lemmas2657.map (fun l => (l.n, l.code)),
       lemmas2658.map (fun l => (l.n, l.code)),
       lemmas2659.map (fun l => (l.n, l.code))])
    (refs :=
      [(3, 6), (3, 1), (4, 1), (4, 2), (2, 1), (4, 3), (5, 0), (4, 0), (5, 1), (5, 3), (4, 18),
       (0, 4), (0, 3), (0, 5), (1, 13)])
    (imports :=
      [(8, 0o233314420133241310144333310424133440134124210414434340141314110),
       (8, 0o114344310443132140241324420433433440341411330114333410332241130),
       (8, 0o123443310313344230344133130442443440243434420433412440134343310),
       (8, 0o332414430233434320334342330444443340123144410334334230144443310),
       (4, 0o143000010330000430100003310),
       (8, 0o234144320341443330134444410113311310341444130334443430133431310),
       (8, 0o433244440134133310114313310344424130144414410334334430143144310),
       (8, 0o333414430113114310244343120443443440233114420334133330144443310),
       (8, 0o141134110243133420433331440433313340144313310444333440213334420),
       (8, 0o341343430421314440143331210121231410443433240113131410444323140),
       (8, 0o124344210243311220212144420433433140433432340144113310421443440),
       (8, 0o144343310111422410341314130434331440314441330443234140132134410),
       (8, 0o211132220433344140334131330443413340141334410332413430124341310),
       (8, 0o143431410142122410334433430144442310431314440331244330142341310),
       (8, 0o334234430143433310324144430133123210122344310434313240143412310)])
    (CycleCode.dead_cons dead2610 <|
      CycleCode.dead_cons dead2631 <|
      CycleCode.dead_cons dead2656 <|
      CycleCode.dead_cons dead2657 <|
      CycleCode.dead_cons dead2658 <|
      CycleCode.dead_cons dead2659 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S4N0.RA1891
