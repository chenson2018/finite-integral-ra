/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S4N0.RA1891.Base
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part949
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2088
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2131
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2294
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2498
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2499
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2505
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2515
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2531
public import Solution.Theory.Chunks9

/-!
# The refutation of $1891_{3013}$, part 2532
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S4N0.RA1891

open Cslib.RelationAlgebra

/-- The lemmas of part 2532. -/
def lemmas2532 : List CycleCode.ChunkLemma :=
  [⟨8, 0o421113240213144220331211130431313340431111340443421340324131430, 0, 1, 4, 3,
    [0x00541853062, 0x11400083241, 0x21534805126, 0x31414380562, 0x40425180346, 0x50452183064,
    0x60608532764, 0x71202356841, 0x80400681340], [0, 1, 2, 3, 4, 5, 5, 6, 7, 8]⟩]

/-- The networks of the lemmas of part 2532 are well formed and occur in no representation. -/
theorem dead2532 : ∀ p ∈ lemmas2532.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunkW _
    (auts := auts)
    (prev :=
      [lemmas949.map (fun l => (l.n, l.code)),
       lemmas2088.map (fun l => (l.n, l.code)),
       lemmas2131.map (fun l => (l.n, l.code)),
       lemmas2294.map (fun l => (l.n, l.code)),
       lemmas2498.map (fun l => (l.n, l.code)),
       lemmas2499.map (fun l => (l.n, l.code)),
       lemmas2505.map (fun l => (l.n, l.code)),
       lemmas2515.map (fun l => (l.n, l.code)),
       lemmas2531.map (fun l => (l.n, l.code))])
    (refs :=
      [(6, 30), (4, 0), (8, 0), (1, 20), (2, 14), (3, 14), (0, 24), (5, 2), (7, 0)])
    (imports :=
      [(8, 0o113431310323344130214313220312143130134334110441432340134114410),
       (5, 0o114400010334000130430004340100044310),
       (8, 0o321443430144141210324141430143344210212414420333413130141432310),
       (8, 0o144423310314414430114434110314444130133244110213144320134343110),
       (8, 0o143443110221332420333143230411341340134433110433311340112434310),
       (8, 0o121312310434413240333411330141434310134143410432141340133144310),
       (8, 0o411424340113434110312231130413443140113242110414323140134343110),
       (8, 0o311334430311443130441341140244231420113341410344434130143423410),
       (6, 0o343140030341400430313003430410011140300443130)])
    (CycleCode.dead_cons dead949 <|
      CycleCode.dead_cons dead2088 <|
      CycleCode.dead_cons dead2131 <|
      CycleCode.dead_cons dead2294 <|
      CycleCode.dead_cons dead2498 <|
      CycleCode.dead_cons dead2499 <|
      CycleCode.dead_cons dead2505 <|
      CycleCode.dead_cons dead2515 <|
      CycleCode.dead_cons dead2531 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S4N0.RA1891
