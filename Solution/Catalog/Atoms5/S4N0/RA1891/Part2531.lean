/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S4N0.RA1891.Base
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part949
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1368
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2083
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2094
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2102
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2105
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2112
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2278
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2372
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2383
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2393
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2500
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2506
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2509
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2530
public import Solution.Theory.Chunks9

/-!
# The refutation of $1891_{3013}$, part 2531
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S4N0.RA1891

open Cslib.RelationAlgebra

/-- The lemmas of part 2531. -/
def lemmas2531 : List CycleCode.ChunkLemma :=
  [⟨8, 0o321443430144141210324141430143344210212414420333413130141432310, 0, 1, 3, 2,
    [0x00783547160, 0x10063740128, 0x21006347218, 0x31442685710, 0x41453187406, 0x50242670815,
    0x61043207168, 0x70638174260, 0x81414785260, 0x91202714865, 0xa0045761028, 0xb1202756841,
    0xc0521874063, 0xd0421485670, 0xe1443781206, 0xf0020136478], [0, 1, 2, 3, 4, 1, 2, 5, 6, 7, 6,
    7, 8, 9, 10, 3, 11, 5, 0, 12, 13, 14, 15]⟩]

/-- The networks of the lemmas of part 2531 are well formed and occur in no representation. -/
theorem dead2531 : ∀ p ∈ lemmas2531.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunkW _
    (auts := auts)
    (prev :=
      [lemmas949.map (fun l => (l.n, l.code)),
       lemmas1368.map (fun l => (l.n, l.code)),
       lemmas2083.map (fun l => (l.n, l.code)),
       lemmas2094.map (fun l => (l.n, l.code)),
       lemmas2102.map (fun l => (l.n, l.code)),
       lemmas2105.map (fun l => (l.n, l.code)),
       lemmas2112.map (fun l => (l.n, l.code)),
       lemmas2278.map (fun l => (l.n, l.code)),
       lemmas2372.map (fun l => (l.n, l.code)),
       lemmas2383.map (fun l => (l.n, l.code)),
       lemmas2393.map (fun l => (l.n, l.code)),
       lemmas2500.map (fun l => (l.n, l.code)),
       lemmas2506.map (fun l => (l.n, l.code)),
       lemmas2509.map (fun l => (l.n, l.code)),
       lemmas2530.map (fun l => (l.n, l.code))])
    (refs :=
      [(0, 18), (9, 31), (5, 25), (2, 3), (0, 19), (1, 15), (11, 18), (7, 1), (8, 19), (10, 2),
       (13, 1), (6, 16), (3, 15), (12, 21), (4, 30), (14, 1)])
    (imports :=
      [(8, 0o112122310214142120321142130134314210334211330412414340132434110),
       (8, 0o434141240412121340143434110334212430133413310321244330121323210),
       (8, 0o124341410334133230132114310134234310341412330411314440243121120),
       (8, 0o332414430113344310314312130142443110213134420434432140144143310),
       (8, 0o214243120113123110244134120124223410134414210433214340113324310),
       (8, 0o441323340143134410314411430433233140314214330233343120134124310),
       (8, 0o134143210223132320434114240311413330441414140323311430222141220),
       (8, 0o214124220212143120333414130143412310443213440134443410123143310),
       (8, 0o442143140114334410423432140113414210313433130143343110114343410),
       (8, 0o431441340343113330414421440423143140134414210341143330133214410),
       (8, 0o314334230211441120334414130411431340132344110334441330121142310),
       (8, 0o433144140331134330241143320144111410333411430224314320414413240),
       (8, 0o324431230233141220123414310143443210341313430121443410421141240),
       (8, 0o342414330321431430234132220121341310124144210314311230431334140),
       (8, 0o112434310321223130143342210224341420413323240414234140133433110),
       (8, 0o332144230121343310143322210414311440434433140124434310123234210)])
    (CycleCode.dead_cons dead949 <|
      CycleCode.dead_cons dead1368 <|
      CycleCode.dead_cons dead2083 <|
      CycleCode.dead_cons dead2094 <|
      CycleCode.dead_cons dead2102 <|
      CycleCode.dead_cons dead2105 <|
      CycleCode.dead_cons dead2112 <|
      CycleCode.dead_cons dead2278 <|
      CycleCode.dead_cons dead2372 <|
      CycleCode.dead_cons dead2383 <|
      CycleCode.dead_cons dead2393 <|
      CycleCode.dead_cons dead2500 <|
      CycleCode.dead_cons dead2506 <|
      CycleCode.dead_cons dead2509 <|
      CycleCode.dead_cons dead2530 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S4N0.RA1891
