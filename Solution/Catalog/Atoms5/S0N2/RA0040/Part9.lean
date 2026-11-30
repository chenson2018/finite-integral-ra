/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S0N2.RA0040.Base
public import Solution.Catalog.Atoms5.S0N2.RA0040.Part0
public import Solution.Catalog.Atoms5.S0N2.RA0040.Part1
public import Solution.Catalog.Atoms5.S0N2.RA0040.Part3
public import Solution.Catalog.Atoms5.S0N2.RA0040.Part4
public import Solution.Catalog.Atoms5.S0N2.RA0040.Part6
public import Solution.Catalog.Atoms5.S0N2.RA0040.Part7
public import Solution.Catalog.Atoms5.S0N2.RA0040.Part8

/-!
# The refutation of $40_{83}$, part 9
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S0N2.RA40

open Cslib.RelationAlgebra

/-- The lemmas of part 9. -/
def lemmas9 : List CycleCode.ChunkLemma :=
  [⟨5, 0o243100010221000310210004110400022230, 0, 1, 1, 3, [0o00000040215, 0o10000340215,
    0o20000340215, 0o30000023015, 0o40100030251, 0o50500503241, 0o60100430251], [0, 1, 2, 3, 3, 3,
    4, 4, 5, 6]⟩,
   ⟨5, 0o311200040213000210320002240300014140, 0, 1, 2, 2, [0o70200002531], [0, 0]⟩,
   ⟨5, 0o414100030412000230210003210400021230, 0, 1, 1, 3, [0o100400253014, 0o110000130245,
    0o120000130245, 0o130400253014, 0o140400053014, 0o40300005234, 0o150000310245, 0o160000310245,
    0o170100010254, 0o200100314250], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9]⟩,
   ⟨5, 0o123200020213000110320004240300014140, 0, 1, 2, 2, [0o70200002531], [0]⟩]

/-- The networks of the lemmas of part 9 are well formed and occur in no representation. -/
theorem dead9 : ∀ p ∈ lemmas9.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunk _
    (auts := auts)
    (prev :=
      [lemmas0.map (fun l => (l.n, l.code)),
       lemmas1.map (fun l => (l.n, l.code)),
       lemmas3.map (fun l => (l.n, l.code)),
       lemmas4.map (fun l => (l.n, l.code)),
       lemmas6.map (fun l => (l.n, l.code)),
       lemmas7.map (fun l => (l.n, l.code)),
       lemmas8.map (fun l => (l.n, l.code))])
    (refs :=
      [(2, 0), (3, 1), (3, 0), (1, 0), (1, 1), (4, 0), (6, 0), (5, 0), (6, 2), (0, 16), (0, 14),
       (6, 1), (5, 1), (0, 17), (0, 15), (5, 2), (6, 3)])
    (imports :=
      [(5, 0o143100020231000310210004410400022230),
       (6, 0o112210020143300220231001310210014410400242230),
       (6, 0o112210020143400220231001310210014410400232230),
       (5, 0o112100020123000220310001140400024230), (5, 0o121200020213000110320002240300014140),
       (6, 0o244430010222300310212003110320031240300441140),
       (6, 0o214430010123200220213003110320034240300414140),
       (5, 0o124400020213000110320003240100034120),
       (6, 0o131220020223200410213002110320014240300114140),
       (6, 0o241340010243100310221002310210044110300322240),
       (6, 0o241340010243100310221002310210044110400322230),
       (6, 0o131220020123200420213002110320014240300114140),
       (5, 0o123400020213000110320004240300034140),
       (6, 0o124330020413400130221003210210044110300432240),
       (6, 0o124330020413400130221003210210044110400432230),
       (5, 0o414300030212000210320003240400041130),
       (6, 0o134320020314400440141003220310043340200132210)])
    (CycleCode.dead_cons dead0 <|
      CycleCode.dead_cons dead1 <|
      CycleCode.dead_cons dead3 <|
      CycleCode.dead_cons dead4 <|
      CycleCode.dead_cons dead6 <|
      CycleCode.dead_cons dead7 <|
      CycleCode.dead_cons dead8 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S0N2.RA40
