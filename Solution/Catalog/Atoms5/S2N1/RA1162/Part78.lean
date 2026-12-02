/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S2N1.RA1162.Base
public import Solution.Catalog.Atoms5.S2N1.RA1162.Part36
public import Solution.Catalog.Atoms5.S2N1.RA1162.Part55
public import Solution.Catalog.Atoms5.S2N1.RA1162.Part61
public import Solution.Catalog.Atoms5.S2N1.RA1162.Part62
public import Solution.Catalog.Atoms5.S2N1.RA1162.Part63
public import Solution.Catalog.Atoms5.S2N1.RA1162.Part66
public import Solution.Catalog.Atoms5.S2N1.RA1162.Part69
public import Solution.Catalog.Atoms5.S2N1.RA1162.Part74
public import Solution.Catalog.Atoms5.S2N1.RA1162.Part76
public import Solution.Catalog.Atoms5.S2N1.RA1162.Part77

/-!
# The refutation of $1162_{1316}$, part 78
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S2N1.RA1162

open Cslib.RelationAlgebra

/-- The lemmas of part 78. -/
def lemmas78 : List CycleCode.ChunkLemma :=
  [⟨7, 0o433341030212320420431204130422042430220341220201222220, 0, 1, 1, 3, [0o00300157024,
    0o11000052147, 0o20204031752, 0o30100123576, 0o40000123567, 0o40100251476], [0, 0, 1, 1, 2, 2,
    3, 4, 5]⟩,
   ⟨7, 0o132224010323420440213202220422024130220234220103222210, 0, 1, 4, 1, [0o50100040375,
    0o60300007162, 0o70000023507, 0o100000045137, 0o110200030745, 0o120000305147, 0o70400070345,
    0o130003064157, 0o140300357402], [0, 1, 2, 3, 3, 1, 4, 4, 5, 1, 6, 7, 8, 8, 5, 6, 6]⟩,
   ⟨7, 0o341422040322210340312201240423032130240222220202124320, 0, 1, 2, 1, [0o60300007140,
    0o60300007160, 0o150100641075, 0o150000640157, 0o160100641570], [0, 0, 1, 2, 3, 4]⟩,
   ⟨7, 0o131242010332240440122301410322022240220322220102342210, 0, 1, 1, 3, [0o50100041275,
    0o60300007062, 0o70000032517, 0o100000145027, 0o110200021745, 0o120000215047, 0o70400071245,
    0o130002164057, 0o140300257413], [0, 1, 2, 3, 3, 1, 4, 4, 5, 6, 6, 7, 8, 8, 5, 6, 6]⟩,
   ⟨6, 0o224120020222200220134003210210012420300223140, 0, 1, 2, 3, [0o60300006450,
    0o60300006540, 0o170300006540, 0o51100005463, 0o200205023641, 0o210606241350, 0o110200045630],
    [0, 1, 2, 3, 4, 5, 1, 6]⟩]

/-- The networks of the lemmas of part 78 are well formed and occur in no representation. -/
theorem dead78 : ∀ p ∈ lemmas78.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunk _
    (auts := auts)
    (prev :=
      [lemmas36.map (fun l => (l.n, l.code)),
       lemmas55.map (fun l => (l.n, l.code)),
       lemmas61.map (fun l => (l.n, l.code)),
       lemmas62.map (fun l => (l.n, l.code)),
       lemmas63.map (fun l => (l.n, l.code)),
       lemmas66.map (fun l => (l.n, l.code)),
       lemmas69.map (fun l => (l.n, l.code)),
       lemmas74.map (fun l => (l.n, l.code)),
       lemmas76.map (fun l => (l.n, l.code)),
       lemmas77.map (fun l => (l.n, l.code))])
    (refs :=
      [(9, 2), (9, 3), (8, 3), (9, 1), (9, 0), (7, 0), (6, 1), (5, 0), (1, 3), (4, 0), (3, 39),
       (2, 5), (9, 5), (3, 3), (9, 4), (0, 0), (9, 6), (9, 7)])
    (imports :=
      [(6, 0o442210030322200340122002210220022220400122230),
       (6, 0o222210020242300220232002320130022410200142420),
       (7, 0o241423020221220320231401220442031430420221330204232220),
       (7, 0o222211020224430220323402240134023210430134430101433410),
       (7, 0o222211020224340220324302240143023210340143340301344340),
       (5, 0o222400020242000220220002320100032210), (4, 0o122000010220000220200002220),
       (5, 0o342200040222000320220002220400022230),
       (6, 0o221240020432300230421001430210022220200341120),
       (5, 0o222200020422000230420002230400022230),
       (6, 0o222230020212400220431002130410022430200431120),
       (7, 0o222223020321240240321402240341021240310221340104331110),
       (6, 0o232240020232300420134002410210022420200343120),
       (6, 0o422330030224400220212002220210043120400432130),
       (6, 0o423420030243200220212004320210034120200222120), (4, 0o222000020220000220200002220),
       (7, 0o242421020132240310132202410123032410230222220201324420),
       (7, 0o413432030221310120222204220413031230240442120202124320)])
    (CycleCode.dead_cons dead36 <|
      CycleCode.dead_cons dead55 <|
      CycleCode.dead_cons dead61 <|
      CycleCode.dead_cons dead62 <|
      CycleCode.dead_cons dead63 <|
      CycleCode.dead_cons dead66 <|
      CycleCode.dead_cons dead69 <|
      CycleCode.dead_cons dead74 <|
      CycleCode.dead_cons dead76 <|
      CycleCode.dead_cons dead77 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S2N1.RA1162
