/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S4N0.RA1891.Base
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part419
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1536
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2343
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2540
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2543
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2547
public import Solution.Theory.Chunks9

/-!
# The refutation of $1891_{3013}$, part 2548
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S4N0.RA1891

open Cslib.RelationAlgebra

/-- The lemmas of part 2548. -/
def lemmas2548 : List CycleCode.ChunkLemma :=
  [⟨8, 0o413314440443333140134313410433333340144134310144333410243134420, 0, 1, 4, 2,
    [0x00516834752, 0x10618437652, 0x21163251084, 0x30246523810, 0x40638542106, 0x51063051248,
    0x60426584301, 0x71243625810], [0, 1, 2, 2, 3, 4, 4, 5, 5, 6, 6, 7, 7]⟩]

/-- The networks of the lemmas of part 2548 are well formed and occur in no representation. -/
theorem dead2548 : ∀ p ∈ lemmas2548.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunkW _
    (auts := auts)
    (prev :=
      [lemmas419.map (fun l => (l.n, l.code)),
       lemmas1536.map (fun l => (l.n, l.code)),
       lemmas2343.map (fun l => (l.n, l.code)),
       lemmas2540.map (fun l => (l.n, l.code)),
       lemmas2543.map (fun l => (l.n, l.code)),
       lemmas2547.map (fun l => (l.n, l.code))])
    (refs :=
      [(5, 0), (0, 24), (3, 1), (2, 25), (1, 6), (3, 2), (2, 7), (4, 7)])
    (imports :=
      [(8, 0o324343130134443210212214320433134140313442330113423110413113140),
       (8, 0o234433120122131310434134240333142330411314340433313140411311340),
       (8, 0o443441340143313410313243430412143140224433120341122230133414410),
       (8, 0o413433340433133140431313340121443310144311210243331420233144420),
       (8, 0o134144310232241320143144310333412430143423310234413420331443330),
       (8, 0o443443140343132430123433410431243240142413310423341440112322210),
       (8, 0o343314130414333440313133130114234110433133140444314340213323420),
       (8, 0o334114430414233340431444140341314330441121440234341420243431320)])
    (CycleCode.dead_cons dead419 <|
      CycleCode.dead_cons dead1536 <|
      CycleCode.dead_cons dead2343 <|
      CycleCode.dead_cons dead2540 <|
      CycleCode.dead_cons dead2543 <|
      CycleCode.dead_cons dead2547 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S4N0.RA1891
