/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S2N1.RA0758.Base
public import Solution.Catalog.Atoms5.S2N1.RA0758.Part0
public import Solution.Catalog.Atoms5.S2N1.RA0758.Part2
public import Solution.Catalog.Atoms5.S2N1.RA0758.Part3
public import Solution.Catalog.Atoms5.S2N1.RA0758.Part4
public import Solution.Catalog.Atoms5.S2N1.RA0758.Part5
public import Solution.Catalog.Atoms5.S2N1.RA0758.Part8
public import Solution.Catalog.Atoms5.S2N1.RA0758.Part9
public import Solution.Catalog.Atoms5.S2N1.RA0758.Part11
public import Solution.Catalog.Atoms5.S2N1.RA0758.Part14
public import Solution.Catalog.Atoms5.S2N1.RA0758.Part16
public import Solution.Catalog.Atoms5.S2N1.RA0758.Part22
public import Solution.Catalog.Atoms5.S2N1.RA0758.Part23
public import Solution.Catalog.Atoms5.S2N1.RA0758.Part26
public import Solution.Catalog.Atoms5.S2N1.RA0758.Part27
public import Solution.Catalog.Atoms5.S2N1.RA0758.Part28

/-!
# The refutation of $758_{1316}$, part 29
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S2N1.RA758

open Cslib.RelationAlgebra

/-- The lemmas of part 29. -/
def lemmas29 : List CycleCode.ChunkLemma :=
  [⟨7, 0o132114010224120420142102210234013320310112440303213140, 0, 1, 2, 4, [0o00000361427,
    0o10100012576, 0o20000021647, 0o31100301276], [0, 1, 2, 3]⟩,
   ⟨7, 0o432113030424110430211202220233013120120111410404124230, 0, 1, 4, 4, [0o41500706415,
    0o50200060715, 0o60100065174, 0o70100104675, 0o101100640175, 0o111200641705, 0o120100365174,
    0o130500704651, 0o50400076541, 0o140500706541, 0o50400074651, 0o50400075461, 0o150500706541,
    0o121500764105, 0o20100064175, 0o160500704651, 0o170500704651, 0o120100346175, 0o201100002571,
    0o210400076541, 0o220500704651, 0o120100354176], [0, 1, 2, 3, 4, 0, 5, 2, 6, 7, 8, 9, 10, 11,
    12, 13, 14, 15, 12, 16, 1, 13, 16, 13, 17, 10, 12, 14, 18, 18, 18, 15, 12, 0, 19, 5, 7, 8, 20,
    16, 21, 9, 17, 10, 11, 12]⟩,
   ⟨7, 0o412111030431240130411302430243011120430121330401344430, 0, 1, 2, 2, [0o121500701652,
    0o230500712546, 0o240205201746], [0, 1, 0, 2]⟩,
   ⟨7, 0o321131040211320220233401120324011440130444210101233410, 0, 1, 2, 2, [0o250504701326,
    0o20100020673], [0, 1]⟩,
   ⟨7, 0o222142020142430210342102340314012340130332110302413440, 0, 1, 2, 2, [0o260302357016],
    [0]⟩]

/-- The networks of the lemmas of part 29 are well formed and occur in no representation. -/
theorem dead29 : ∀ p ∈ lemmas29.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunk _
    (auts := auts)
    (prev :=
      [lemmas0.map (fun l => (l.n, l.code)),
       lemmas2.map (fun l => (l.n, l.code)),
       lemmas3.map (fun l => (l.n, l.code)),
       lemmas4.map (fun l => (l.n, l.code)),
       lemmas5.map (fun l => (l.n, l.code)),
       lemmas8.map (fun l => (l.n, l.code)),
       lemmas9.map (fun l => (l.n, l.code)),
       lemmas11.map (fun l => (l.n, l.code)),
       lemmas14.map (fun l => (l.n, l.code)),
       lemmas16.map (fun l => (l.n, l.code)),
       lemmas22.map (fun l => (l.n, l.code)),
       lemmas23.map (fun l => (l.n, l.code)),
       lemmas26.map (fun l => (l.n, l.code)),
       lemmas27.map (fun l => (l.n, l.code)),
       lemmas28.map (fun l => (l.n, l.code))])
    (refs :=
      [(5, 31), (14, 0), (12, 0), (14, 1), (2, 46), (8, 0), (14, 2), (7, 12), (7, 13), (2, 42),
       (6, 2), (1, 50), (4, 11), (9, 8), (10, 5), (0, 110), (11, 0), (3, 1), (0, 4), (13, 3),
       (13, 4), (13, 5), (13, 6)])
    (imports :=
      [(7, 0o334112040231210420131403410243011420430121330302134440),
       (6, 0o412230030413100130341002140310024340300411140),
       (5, 0o313400040123000110310004240300034140),
       (6, 0o342320040312400340341002140310042340400231130),
       (6, 0o411310030324100140413001230140043110100114310),
       (5, 0o331400040431000430410001430100031110),
       (6, 0o413420030411300130124004110310031240100243110),
       (6, 0o411310030244100120413001330140043110400114330),
       (6, 0o441430030211400320431001130410031430300431140),
       (6, 0o413430030112400110431004130410032430100431110),
       (6, 0o223420020414300230124004110310033240100243110),
       (6, 0o311340040241300120431001330410041430100341110),
       (6, 0o311340040412300130431001130410042430100341110),
       (6, 0o333340040412300430431004130410042430100341110),
       (6, 0o334340040241300420431003330410041430100341110),
       (6, 0o322140040241300220431002330410011430100341110),
       (5, 0o213400020431000130410004430300031140),
       (6, 0o441230030211400320431001130410021430100431110),
       (6, 0o321140040241300220431001330410011430100341110),
       (7, 0o234341020223230420321103240111044210430321130101411410),
       (7, 0o142443010342110340324102340211032220430313130104111410),
       (7, 0o243232020221240320134104210214021420310423140102313110),
       (7, 0o423311030344120240134204310223043420420113230301224240)])
    (CycleCode.dead_cons dead0 <|
      CycleCode.dead_cons dead2 <|
      CycleCode.dead_cons dead3 <|
      CycleCode.dead_cons dead4 <|
      CycleCode.dead_cons dead5 <|
      CycleCode.dead_cons dead8 <|
      CycleCode.dead_cons dead9 <|
      CycleCode.dead_cons dead11 <|
      CycleCode.dead_cons dead14 <|
      CycleCode.dead_cons dead16 <|
      CycleCode.dead_cons dead22 <|
      CycleCode.dead_cons dead23 <|
      CycleCode.dead_cons dead26 <|
      CycleCode.dead_cons dead27 <|
      CycleCode.dead_cons dead28 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S2N1.RA758
