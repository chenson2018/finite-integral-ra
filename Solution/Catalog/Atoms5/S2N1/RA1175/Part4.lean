/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S2N1.RA1175.Base
public import Solution.Catalog.Atoms5.S2N1.RA1175.Part0
public import Solution.Catalog.Atoms5.S2N1.RA1175.Part1
public import Solution.Catalog.Atoms5.S2N1.RA1175.Part2
public import Solution.Catalog.Atoms5.S2N1.RA1175.Part3

/-!
# The refutation of $1175_{1316}$, part 4
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S2N1.RA1175

open Cslib.RelationAlgebra

/-- The lemmas of part 4. -/
def lemmas4 : List CycleCode.ChunkLemma :=
  [⟨5, 0o432200030422000430220002220400022230, 0, 1, 2, 4, [0o00400154032, 0o10200431520], [0,
    1]⟩,
   ⟨6, 0o243210020342100340221004320210022220400111130, 0, 1, 1, 3, [0o20000543216], [0]⟩,
   ⟨6, 0o221240020414300230342001140320023340200342220, 0, 1, 2, 2, [0o30400062031], [0]⟩,
   ⟨6, 0o441340030412300330224001120410042230200343120, 0, 1, 2, 2, [0o30400064130], [0, 0]⟩,
   ⟨6, 0o311240040212300120432001130420022430200342220, 0, 1, 2, 2, [0o30400063021,
    0o30400064150], [0, 1]⟩,
   ⟨6, 0o244340020214200320324003140230043220200323420, 0, 1, 2, 2, [0o30400062130], [0, 0]⟩,
   ⟨6, 0o234210020213300420322003140220024220400142230, 0, 1, 4, 2, [0o30400063152,
    0o40300356012, 0o50200405613], [0, 1, 2, 1]⟩,
   ⟨7, 0o422423030441220230312402340222031120430222230204232420, 0, 1, 2, 4, [0o20100645071],
    [0]⟩,
   ⟨7, 0o342221040432230330242102420321022340210222220401411130, 0, 1, 1, 3, [0o20000345217],
    [0]⟩,
   ⟨7, 0o432221030324230440322102240321023240210222220401411130, 0, 1, 1, 4, [0o20100354271],
    [0]⟩,
   ⟨7, 0o212442020322240140322402240223032220310322240202334120, 0, 1, 2, 2, [0o20300357061,
    0o60300007531], [0, 1]⟩,
   ⟨7, 0o231232020442230430314201340423022130240423220202424320, 0, 1, 2, 2, [0o20300527016],
    [0]⟩,
   ⟨7, 0o231223020142320410212301320432022130420242430204242220, 0, 1, 2, 2, [0o60300007520,
    0o20300527106], [0, 1]⟩]

/-- The networks of the lemmas of part 4 are well formed and occur in no representation. -/
theorem dead4 : ∀ p ∈ lemmas4.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunk _
    (auts := auts)
    (prev :=
      [lemmas0.map (fun l => (l.n, l.code)),
       lemmas1.map (fun l => (l.n, l.code)),
       lemmas2.map (fun l => (l.n, l.code)),
       lemmas3.map (fun l => (l.n, l.code))])
    (refs :=
      [(3, 1), (1, 1), (3, 0), (3, 2), (1, 2), (0, 2), (2, 0)])
    (imports :=
      [(6, 0o324220040222200220243003220220022320400224230),
       (6, 0o424320030244200220324003340320043240200223220),
       (6, 0o243220020342200340222004320220022220400222230),
       (5, 0o222200020243000220220002320400024230),
       (6, 0o432230030312400440324002140320022240200433220),
       (6, 0o321320040143200210423001330240044220200224320), (4, 0o222000020220000220200002220)])
    (CycleCode.dead_cons dead0 <|
      CycleCode.dead_cons dead1 <|
      CycleCode.dead_cons dead2 <|
      CycleCode.dead_cons dead3 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S2N1.RA1175
