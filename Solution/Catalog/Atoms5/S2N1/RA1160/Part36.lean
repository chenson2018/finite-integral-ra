/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S2N1.RA1160.Base
public import Solution.Catalog.Atoms5.S2N1.RA1160.Part0
public import Solution.Catalog.Atoms5.S2N1.RA1160.Part5
public import Solution.Catalog.Atoms5.S2N1.RA1160.Part14
public import Solution.Catalog.Atoms5.S2N1.RA1160.Part20
public import Solution.Catalog.Atoms5.S2N1.RA1160.Part32
public import Solution.Catalog.Atoms5.S2N1.RA1160.Part33
public import Solution.Catalog.Atoms5.S2N1.RA1160.Part34

/-!
# The refutation of $1160_{1316}$, part 36
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S2N1.RA1160

open Cslib.RelationAlgebra

/-- The lemmas of part 36. -/
def lemmas36 : List CycleCode.ChunkLemma :=
  [⟨7, 0o423243030222130220132404210341022440310312340104431110, 0, 1, 2, 2, [0o01106410573,
    0o10607543102, 0o21303147620], [0, 1, 2]⟩,
   ⟨7, 0o341211040213220320324401140233024220220123420101234210, 0, 1, 2, 3, [0o31000350267,
    0o31100532076, 0o40000315047, 0o50006432017, 0o60500740563], [0, 1, 2, 3, 4]⟩]

/-- The networks of the lemmas of part 36 are well formed and occur in no representation. -/
theorem dead36 : ∀ p ∈ lemmas36.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunk _
    (auts := auts)
    (prev :=
      [lemmas0.map (fun l => (l.n, l.code)),
       lemmas5.map (fun l => (l.n, l.code)),
       lemmas14.map (fun l => (l.n, l.code)),
       lemmas20.map (fun l => (l.n, l.code)),
       lemmas32.map (fun l => (l.n, l.code)),
       lemmas33.map (fun l => (l.n, l.code)),
       lemmas34.map (fun l => (l.n, l.code))])
    (refs :=
      [(6, 17), (1, 23), (2, 0), (0, 3), (3, 10), (4, 15), (5, 26)])
    (imports :=
      [(7, 0o234324020232110420112403410321042140220212220303131240),
       (7, 0o244223020221320320124303210413021230140243110104244310),
       (7, 0o314341040224310120424303230242043220240343320101142310),
       (6, 0o142130010243100320212002320210014120400412130),
       (6, 0o313410040213400120223004120320034240100134210),
       (7, 0o412112030324410140233402220223013420120134210402134230),
       (6, 0o124330010423300230214003220410044130100443110)])
    (CycleCode.dead_cons dead0 <|
      CycleCode.dead_cons dead5 <|
      CycleCode.dead_cons dead14 <|
      CycleCode.dead_cons dead20 <|
      CycleCode.dead_cons dead32 <|
      CycleCode.dead_cons dead33 <|
      CycleCode.dead_cons dead34 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S2N1.RA1160
