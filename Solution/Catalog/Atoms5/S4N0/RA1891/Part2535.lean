/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S4N0.RA1891.Base
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part951
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1033
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1517
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1891
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1941
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2034
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2109
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2110
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2156
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2230
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2287
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2500
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2501
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2506
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2508
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2517
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2524
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2534
public import Solution.Theory.Chunks9

/-!
# The refutation of $1891_{3013}$, part 2535
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S4N0.RA1891

open Cslib.RelationAlgebra

/-- The lemmas of part 2535. -/
def lemmas2535 : List CycleCode.ChunkLemma :=
  [⟨8, 0o231323120131434310343441330414331440123243110133344210114433310, 0, 1, 2, 4,
    [0x01658426017, 0x11781047265, 0x21247560821, 0x31658267401, 0x40404587012, 0x50648067512,
    0x61104752186, 0x71226504817, 0x81404187256, 0x90060427158, 0xa0217056842, 0xb0247216805,
    0xc0370158624, 0xd1070354268], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13]⟩,
   ⟨8, 0o332113230413423340343412130311413430314143130433241140323144330, 0, 1, 4, 4,
    [0xe1213750842, 0xf0300038150, 0x21227503841, 0xf0300058031, 0x101608502137, 0x111782301457,
    0x120785230714, 0x31658407231, 0x40402587314, 0x50628307514, 0x90003247158, 0xa0217350824],
    [0, 0, 1, 1, 2, 3, 3, 4, 4, 5, 6, 6, 7, 8, 9, 10, 11]⟩]

/-- The networks of the lemmas of part 2535 are well formed and occur in no representation. -/
theorem dead2535 : ∀ p ∈ lemmas2535.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunkW _
    (auts := auts)
    (prev :=
      [lemmas951.map (fun l => (l.n, l.code)),
       lemmas1033.map (fun l => (l.n, l.code)),
       lemmas1517.map (fun l => (l.n, l.code)),
       lemmas1891.map (fun l => (l.n, l.code)),
       lemmas1941.map (fun l => (l.n, l.code)),
       lemmas2034.map (fun l => (l.n, l.code)),
       lemmas2109.map (fun l => (l.n, l.code)),
       lemmas2110.map (fun l => (l.n, l.code)),
       lemmas2156.map (fun l => (l.n, l.code)),
       lemmas2230.map (fun l => (l.n, l.code)),
       lemmas2287.map (fun l => (l.n, l.code)),
       lemmas2500.map (fun l => (l.n, l.code)),
       lemmas2501.map (fun l => (l.n, l.code)),
       lemmas2506.map (fun l => (l.n, l.code)),
       lemmas2508.map (fun l => (l.n, l.code)),
       lemmas2517.map (fun l => (l.n, l.code)),
       lemmas2524.map (fun l => (l.n, l.code)),
       lemmas2534.map (fun l => (l.n, l.code))])
    (refs :=
      [(14, 20), (6, 18), (17, 0), (8, 30), (1, 0), (12, 27), (16, 3), (13, 1), (7, 4), (10, 13),
       (15, 19), (2, 12), (15, 20), (0, 14), (4, 14), (3, 5), (5, 14), (11, 24), (9, 1)])
    (imports :=
      [(8, 0o244133420211231420144314110341211430342324430113331410441122140),
       (8, 0o322411230134143210414332340114444110224114120341434230123344410),
       (8, 0o144411310421324440131434210333441330241131320231243420134341310),
       (8, 0o141443310231423420321411330243441220114441410433243140133144310),
       (7, 0o331341030134430310424201340132034210130444310101322310),
       (8, 0o333134130241242320414133440213411120332324130434413340112342310),
       (8, 0o413412340141314110424423440432141240123134310342142230134213410),
       (8, 0o344121230134142410342344330421114440231212220311431330422411140),
       (8, 0o412143340321144130341342230422111440242411220433432440134412310),
       (8, 0o434231440331142330114334310213321120331314130441433340142331410),
       (8, 0o314344130132112110442334340123332410434412240334133330112334310),
       (8, 0o114313310232313120143334310341432430141133410223131420433341240),
       (8, 0o133122110142433310443143440213312420132243110432313340113432310),
       (8, 0o144122410434432440331124330441214340142241410342311430142222410),
       (8, 0o143431310133144410423213340114443210334313130211424320134144110),
       (5, 0o114400010434000140430004340100044310),
       (7, 0o431343040143340310443201440341033430140433410103421410),
       (8, 0o413311340443141140314313430431233140134114310421431340431124240),
       (8, 0o131444210341343330331411430411341340234431120324441330123134210)])
    (CycleCode.dead_cons dead951 <|
      CycleCode.dead_cons dead1033 <|
      CycleCode.dead_cons dead1517 <|
      CycleCode.dead_cons dead1891 <|
      CycleCode.dead_cons dead1941 <|
      CycleCode.dead_cons dead2034 <|
      CycleCode.dead_cons dead2109 <|
      CycleCode.dead_cons dead2110 <|
      CycleCode.dead_cons dead2156 <|
      CycleCode.dead_cons dead2230 <|
      CycleCode.dead_cons dead2287 <|
      CycleCode.dead_cons dead2500 <|
      CycleCode.dead_cons dead2501 <|
      CycleCode.dead_cons dead2506 <|
      CycleCode.dead_cons dead2508 <|
      CycleCode.dead_cons dead2517 <|
      CycleCode.dead_cons dead2524 <|
      CycleCode.dead_cons dead2534 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S4N0.RA1891
