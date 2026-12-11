/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S4N0.RA1891.Base
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1319
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1556
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1617
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1746
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1813
public import Solution.Theory.Chunks9

/-!
# The refutation of $1891_{3013}$, part 1814
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S4N0.RA1891

open Cslib.RelationAlgebra

/-- The lemmas of part 1814. -/
def lemmas1814 : List CycleCode.ChunkLemma :=
  [⟨8, 0o412133440411443140431132140432411340421341340233412220143341310, 0, 1, 3, 3,
    [0x01010356248, 0x10136215084, 0x20361258403, 0x30053602148], [0, 1, 2, 3]⟩,
   ⟨8, 0o311122430431123140343141330413411440343213130442213440143443410, 0, 1, 3, 3,
    [0x40206214873, 0x50781350642, 0x60445280173], [0, 0, 1, 2]⟩]

/-- The networks of the lemmas of part 1814 are well formed and occur in no representation. -/
theorem dead1814 : ∀ p ∈ lemmas1814.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunkW _
    (auts := auts)
    (prev :=
      [lemmas1319.map (fun l => (l.n, l.code)),
       lemmas1556.map (fun l => (l.n, l.code)),
       lemmas1617.map (fun l => (l.n, l.code)),
       lemmas1746.map (fun l => (l.n, l.code)),
       lemmas1813.map (fun l => (l.n, l.code))])
    (refs :=
      [(4, 1), (4, 2), (1, 5), (3, 17), (4, 6), (0, 8), (2, 0)])
    (imports :=
      [(8, 0o121322410144434210413321440313234130313243130412333140144223110),
       (8, 0o142313410444341440213132420113234110324133130343413230141324410),
       (8, 0o444113140213212420113344110443313140333123430443133340112433410),
       (8, 0o343114230114242410344143130314314430232124120234414320122432310),
       (8, 0o341434330123231410413231240332443130114323310314322130131344110),
       (8, 0o341311330411234440431431140443331340344121430311343430134334110),
       (8, 0o311431430314114130344231130333444430143314310241123420144343410)])
    (CycleCode.dead_cons dead1319 <|
      CycleCode.dead_cons dead1556 <|
      CycleCode.dead_cons dead1617 <|
      CycleCode.dead_cons dead1746 <|
      CycleCode.dead_cons dead1813 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S4N0.RA1891
