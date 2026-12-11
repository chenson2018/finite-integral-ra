/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S4N0.RA1891.Base
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1629
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1891
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1959
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2360
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2498
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2576
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2582
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2590
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2605
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2609
public import Solution.Theory.Chunks9

/-!
# The refutation of $1891_{3013}$, part 2610
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S4N0.RA1891

open Cslib.RelationAlgebra

/-- The lemmas of part 2610. -/
def lemmas2610 : List CycleCode.ChunkLemma :=
  [⟨8, 0o312434330433444140333132330414143340434343140324414330134314210, 0, 1, 3, 3,
    [0x01400087310, 0x11100015083, 0x21200036804, 0x30608316504, 0x40400685304, 0x11300028451],
    [0, 0, 1, 2, 3, 4, 1, 1, 1, 1, 5, 0, 0, 0, 0]⟩,
   ⟨8, 0o444313340334243430132444310433134340114122310423443140133414210, 0, 1, 4, 3,
    [0x21200056810, 0x31608746501, 0x20400084513], [0, 1, 0, 1, 2, 2]⟩,
   ⟨8, 0o134434110343133330344444430133443410322314330134343210113442310, 0, 1, 3, 4,
    [0x50557841326, 0x11100076085, 0x30608574601, 0x60043726158, 0x21200054801, 0x70000246358,
    0x40400486501], [0, 1, 2, 3, 1, 4, 2, 5, 1, 6]⟩,
   ⟨8, 0o211132220433344140334131330443413340141334410332413430124341310, 0, 1, 3, 4,
    [0x20200024810, 0x40400482601, 0x80165107482, 0x30608634201, 0x21400083215, 0x11100032086],
    [0, 0, 0, 1, 2, 0, 0, 0, 3, 3, 3, 4, 4, 1, 4, 4, 5]⟩,
   ⟨8, 0o144343310111422410341314130434331440314441330443234140132134410, 0, 1, 4, 3,
    [0x21200024810, 0x41400482701, 0x91176034182, 0x31608754201, 0x20400085213], [0, 0, 0, 1, 2,
    1, 3, 0, 0, 3, 0, 4, 4]⟩,
   ⟨8, 0o143431410142122410334433430144442310431314440331244330142341310, 0, 1, 4, 3,
    [0x20200025801, 0x41400584201, 0x20400083417, 0x31608235401, 0x21200045810, 0x91126075184],
    [0, 0, 1, 0, 0, 0, 1, 2, 3, 3, 2, 4, 5]⟩]

/-- The networks of the lemmas of part 2610 are well formed and occur in no representation. -/
theorem dead2610 : ∀ p ∈ lemmas2610.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunkW _
    (auts := auts)
    (prev :=
      [lemmas1629.map (fun l => (l.n, l.code)),
       lemmas1891.map (fun l => (l.n, l.code)),
       lemmas1959.map (fun l => (l.n, l.code)),
       lemmas2360.map (fun l => (l.n, l.code)),
       lemmas2498.map (fun l => (l.n, l.code)),
       lemmas2576.map (fun l => (l.n, l.code)),
       lemmas2582.map (fun l => (l.n, l.code)),
       lemmas2590.map (fun l => (l.n, l.code)),
       lemmas2605.map (fun l => (l.n, l.code)),
       lemmas2609.map (fun l => (l.n, l.code))])
    (refs :=
      [(4, 0), (1, 5), (5, 6), (9, 0), (8, 0), (7, 13), (3, 1), (6, 10), (2, 1), (0, 5)])
    (imports :=
      [(5, 0o114400010334000130430004340100044310), (5, 0o114400010434000140430004340100044310),
       (5, 0o413300040134000110430003340100034310),
       (7, 0o133134010333440330411403340443013140330341430104443310),
       (6, 0o443430040113400410333003130440043340100343410),
       (8, 0o313444330144431110341143430313444430213441120334313130131443310),
       (8, 0o143433310433241440314313330114243110334324130443434340131124410),
       (6, 0o313440030413300140334003130410043340100434110),
       (8, 0o444233340131314410123434310243321220123333410443143240134333410),
       (8, 0o144343310211223420341334130311431430344421130433231440133344310)])
    (CycleCode.dead_cons dead1629 <|
      CycleCode.dead_cons dead1891 <|
      CycleCode.dead_cons dead1959 <|
      CycleCode.dead_cons dead2360 <|
      CycleCode.dead_cons dead2498 <|
      CycleCode.dead_cons dead2576 <|
      CycleCode.dead_cons dead2582 <|
      CycleCode.dead_cons dead2590 <|
      CycleCode.dead_cons dead2605 <|
      CycleCode.dead_cons dead2609 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S4N0.RA1891
