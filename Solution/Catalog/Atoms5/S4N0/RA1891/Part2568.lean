/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S4N0.RA1891.Base
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part226
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part330
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part964
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part987
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1891
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2373
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2539
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2557
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2560
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2566
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2567
public import Solution.Theory.Chunks9

/-!
# The refutation of $1891_{3013}$, part 2568
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S4N0.RA1891

open Cslib.RelationAlgebra

/-- The lemmas of part 2568. -/
def lemmas2568 : List CycleCode.ChunkLemma :=
  [⟨8, 0o133444310142143310234343420113442310313414130114433110433443140, 0, 1, 3, 3,
    [0x00240756813, 0x11271654803, 0x20271653804, 0x31100013285, 0x40648750613, 0x50540876513],
    [0, 1, 2, 0, 1, 2, 3, 4, 5]⟩,
   ⟨8, 0o311344430314433130411141140341334130344441430334311430243434320, 0, 1, 2, 3,
    [0x60175136480, 0x70156371480, 0x81041753608, 0x90226730814, 0xa0243162857, 0x31400082341,
    0xb0030617428, 0xc0510826437, 0xd1780763542, 0xe0157241086], [0, 1, 2, 3, 4, 5, 5, 6, 7, 0, 1,
    2, 8, 9]⟩]

/-- The networks of the lemmas of part 2568 are well formed and occur in no representation. -/
theorem dead2568 : ∀ p ∈ lemmas2568.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunkW _
    (auts := auts)
    (prev :=
      [lemmas226.map (fun l => (l.n, l.code)),
       lemmas330.map (fun l => (l.n, l.code)),
       lemmas964.map (fun l => (l.n, l.code)),
       lemmas987.map (fun l => (l.n, l.code)),
       lemmas1891.map (fun l => (l.n, l.code)),
       lemmas2373.map (fun l => (l.n, l.code)),
       lemmas2539.map (fun l => (l.n, l.code)),
       lemmas2557.map (fun l => (l.n, l.code)),
       lemmas2560.map (fun l => (l.n, l.code)),
       lemmas2566.map (fun l => (l.n, l.code)),
       lemmas2567.map (fun l => (l.n, l.code))])
    (refs :=
      [(10, 0), (3, 14), (5, 9), (4, 5), (0, 21), (1, 27), (2, 15), (2, 16), (2, 17), (10, 4),
       (6, 10), (9, 1), (8, 22), (7, 22), (8, 11)])
    (imports :=
      [(8, 0o432443140343343330314442430143343110142434410313443430113432110),
       (8, 0o314414330344431130133424410213444320131143110424343340431241240),
       (8, 0o413443340431343140124343310314241230231434120313434330433421140),
       (5, 0o114400010434000140430004340100044310),
       (8, 0o132443110143434310331442430413343340343441130423343440114433210),
       (8, 0o413423140333443130141343310134443410142241310333434430113442310),
       (8, 0o143311410113424410431323140431433340113141310231231120244243320),
       (8, 0o311142430433113140343141330414413440132413110232114320243442320),
       (8, 0o113414210313424130144313110143243410331144430424233340224121220),
       (8, 0o443313440343131430341413430414333440223111120323344230141133210),
       (8, 0o311424130443113140333141430413343340114213110444113140113434410),
       (8, 0o444333440324332430331414230413334340141331110433343440142131310),
       (8, 0o233314420233344320113443310443433140143133410314443430344443130),
       (8, 0o211132220343344130441131440341313430144331410312411430324334130),
       (8, 0o114144310414443140433244140132114310233443320234422320133413310)])
    (CycleCode.dead_cons dead226 <|
      CycleCode.dead_cons dead330 <|
      CycleCode.dead_cons dead964 <|
      CycleCode.dead_cons dead987 <|
      CycleCode.dead_cons dead1891 <|
      CycleCode.dead_cons dead2373 <|
      CycleCode.dead_cons dead2539 <|
      CycleCode.dead_cons dead2557 <|
      CycleCode.dead_cons dead2560 <|
      CycleCode.dead_cons dead2566 <|
      CycleCode.dead_cons dead2567 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S4N0.RA1891
