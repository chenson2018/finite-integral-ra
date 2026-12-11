/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S4N0.RA1891.Base
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part313
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part927
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1523
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1542
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1729
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1891
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1975
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2034
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2053
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2498
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2515
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2540
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2542
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2572
public import Solution.Theory.Chunks9

/-!
# The refutation of $1891_{3013}$, part 2573
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S4N0.RA1891

open Cslib.RelationAlgebra

/-- The lemmas of part 2573. -/
def lemmas2573 : List CycleCode.ChunkLemma :=
  [⟨8, 0o334144330441344340124314410433311240133434310144433310134133410, 0, 1, 4, 3,
    [0x01100746180, 0x10784567031, 0x21352418073, 0x31608574601, 0x40400087163, 0x51526841037,
    0x61200037810, 0x71400481632, 0x81167102384], [0, 1, 0, 2, 3, 4, 5, 6, 0, 0, 3, 4, 7, 0, 8,
    3]⟩,
   ⟨8, 0o314143230334141130432434340413114340332412130423443340121312210, 0, 1, 3, 3,
    [0x90236241875, 0xa0648623157, 0xb0163710485], [0, 1, 2]⟩,
   ⟨8, 0o141322310343314430314241430442333140124234410432122240134434310, 0, 1, 4, 4,
    [0x91254760832, 0xc1176504182, 0xa1668475023], [0, 1, 2]⟩,
   ⟨8, 0o413114340134134110144413310434414440313114330344344130134143410, 0, 1, 3, 3,
    [0xd1668301472, 0xe0037461058, 0x31005120438, 0x61400087610, 0xf0100031784, 0x101060431758],
    [0, 1, 2, 3, 4, 3, 5]⟩]

/-- The networks of the lemmas of part 2573 are well formed and occur in no representation. -/
theorem dead2573 : ∀ p ∈ lemmas2573.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunkW _
    (auts := auts)
    (prev :=
      [lemmas313.map (fun l => (l.n, l.code)),
       lemmas927.map (fun l => (l.n, l.code)),
       lemmas1523.map (fun l => (l.n, l.code)),
       lemmas1542.map (fun l => (l.n, l.code)),
       lemmas1729.map (fun l => (l.n, l.code)),
       lemmas1891.map (fun l => (l.n, l.code)),
       lemmas1975.map (fun l => (l.n, l.code)),
       lemmas2034.map (fun l => (l.n, l.code)),
       lemmas2053.map (fun l => (l.n, l.code)),
       lemmas2498.map (fun l => (l.n, l.code)),
       lemmas2515.map (fun l => (l.n, l.code)),
       lemmas2540.map (fun l => (l.n, l.code)),
       lemmas2542.map (fun l => (l.n, l.code)),
       lemmas2572.map (fun l => (l.n, l.code))])
    (refs :=
      [(10, 0), (6, 12), (0, 9), (13, 3), (11, 0), (1, 28), (9, 0), (7, 14), (4, 18), (13, 0),
       (13, 1), (12, 17), (12, 1), (8, 29), (3, 25), (5, 5), (2, 15)])
    (imports :=
      [(6, 0o343140030341400430313003430410011140300443130),
       (8, 0o121344310144343210431231440341434330314431430314421130333344130),
       (8, 0o314314230411331140414334140413431140343134130444333440121343410),
       (7, 0o331134030413140340344301130344013430330314430104434310),
       (6, 0o431430040133400310431001340430043340100341310),
       (8, 0o414131340433314140143334310443313440143333410441133440134333410),
       (5, 0o114400010334000130430004340100044310),
       (7, 0o431343040143340310443201440341033430140433410103421410),
       (8, 0o433411340343143330114443410343443130144114410331443430133444310),
       (8, 0o434311340134333310141424310324434430334131230211344320133244110),
       (8, 0o231434420311342330144331110342441430331334430434432340142341310),
       (8, 0o434133340132413310324214330133412210133344310443123340133143410),
       (8, 0o134121210433144340342134330413413440233212120331413330124343310),
       (8, 0o133443110144133310413143440134344110334413330443314340113434410),
       (8, 0o144134110344314430344134430341114430143334410134111410314313330),
       (5, 0o114400010434000140430004340100044310),
       (8, 0o343431130341414430334143430113341310334344130131113310414434340)])
    (CycleCode.dead_cons dead313 <|
      CycleCode.dead_cons dead927 <|
      CycleCode.dead_cons dead1523 <|
      CycleCode.dead_cons dead1542 <|
      CycleCode.dead_cons dead1729 <|
      CycleCode.dead_cons dead1891 <|
      CycleCode.dead_cons dead1975 <|
      CycleCode.dead_cons dead2034 <|
      CycleCode.dead_cons dead2053 <|
      CycleCode.dead_cons dead2498 <|
      CycleCode.dead_cons dead2515 <|
      CycleCode.dead_cons dead2540 <|
      CycleCode.dead_cons dead2542 <|
      CycleCode.dead_cons dead2572 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S4N0.RA1891
