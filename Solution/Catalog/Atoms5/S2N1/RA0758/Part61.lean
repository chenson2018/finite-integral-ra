/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S2N1.RA0758.Base
public import Solution.Catalog.Atoms5.S2N1.RA0758.Part26
public import Solution.Catalog.Atoms5.S2N1.RA0758.Part43
public import Solution.Catalog.Atoms5.S2N1.RA0758.Part49
public import Solution.Catalog.Atoms5.S2N1.RA0758.Part60

/-!
# The refutation of $758_{1316}$, part 61
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S2N1.RA758

open Cslib.RelationAlgebra

/-- The lemmas of part 61. -/
def lemmas61 : List CycleCode.ChunkLemma :=
  [⟨4, 0o111000010430000130400001430, 0, 1, 2, 3, [0o00400041023, 0o10100023041, 0o20200020413,
    0o30100020341, 0o31100010342], [0, 1, 2, 3, 4]⟩]

/-- The networks of the lemmas of part 61 are well formed and occur in no representation. -/
theorem dead61 : ∀ p ∈ lemmas61.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunk _
    (auts := auts)
    (prev :=
      [lemmas26.map (fun l => (l.n, l.code)),
       lemmas43.map (fun l => (l.n, l.code)),
       lemmas49.map (fun l => (l.n, l.code)),
       lemmas60.map (fun l => (l.n, l.code))])
    (refs :=
      [(1, 0), (3, 0), (2, 0), (0, 0)])
    (imports :=
      [(5, 0o321400040431000230410001430100031110), (5, 0o131400010141000410230001320300031440),
       (5, 0o334100040231000420320003440100011210), (5, 0o313400040123000110310004240300034140)])
    (CycleCode.dead_cons dead26 <|
      CycleCode.dead_cons dead43 <|
      CycleCode.dead_cons dead49 <|
      CycleCode.dead_cons dead60 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S2N1.RA758
