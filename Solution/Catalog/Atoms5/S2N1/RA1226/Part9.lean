/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S2N1.RA1226.Base
public import Solution.Catalog.Atoms5.S2N1.RA1226.Part0
public import Solution.Catalog.Atoms5.S2N1.RA1226.Part1
public import Solution.Catalog.Atoms5.S2N1.RA1226.Part2
public import Solution.Catalog.Atoms5.S2N1.RA1226.Part3
public import Solution.Catalog.Atoms5.S2N1.RA1226.Part6
public import Solution.Catalog.Atoms5.S2N1.RA1226.Part8

/-!
# The refutation of $1226_{1316}$, part 9
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S2N1.RA1226

open Cslib.RelationAlgebra

/-- The lemmas of part 9. -/
def lemmas9 : List CycleCode.ChunkLemma :=
  [⟨5, 0o331100040111000410110001110100011110, 0, 1, 2, 2, [0o00100321054, 0o10100321054,
    0o20100213054, 0o30100213054, 0o40100421053, 0o50100321054, 0o20100312054, 0o30100312054,
    0o60400251043, 0o70400153042, 0o100100312054, 0o40100431052, 0o50100231054, 0o60400351042,
    0o70400152043, 0o100100213054, 0o110100132054, 0o120100132054, 0o130100132054], [0, 1, 2, 3,
    4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18]⟩,
   ⟨5, 0o111100010134000110110001410100013110, 0, 1, 3, 2, [0o140500541230, 0o150100021453,
    0o160100041253, 0o150100041253, 0o170100041253], [0, 1, 2, 3, 4]⟩,
   ⟨5, 0o223300020114000210410004130100043110, 0, 1, 1, 1, [0o150400053140, 0o150200023540,
    0o200000321045, 0o150400052041, 0o210400352041, 0o220000342015, 0o210400253140,
    0o220000243105], [0, 1, 2, 3, 4, 5, 0, 6, 7]⟩]

/-- The networks of the lemmas of part 9 are well formed and occur in no representation. -/
theorem dead9 : ∀ p ∈ lemmas9.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunk _
    (auts := auts)
    (prev :=
      [lemmas0.map (fun l => (l.n, l.code)),
       lemmas1.map (fun l => (l.n, l.code)),
       lemmas2.map (fun l => (l.n, l.code)),
       lemmas3.map (fun l => (l.n, l.code)),
       lemmas6.map (fun l => (l.n, l.code)),
       lemmas8.map (fun l => (l.n, l.code))])
    (refs :=
      [(4, 0), (4, 1), (4, 2), (4, 3), (5, 0), (5, 1), (1, 0), (5, 2), (4, 4), (3, 0), (3, 1),
       (3, 2), (5, 5), (2, 0), (5, 6), (5, 7), (0, 8), (0, 12), (5, 8)])
    (imports :=
      [(6, 0o111240010112400110121001110210022220200331120),
       (6, 0o111240010112400110121001110210022220300331140),
       (6, 0o111240010112100110134001110210022420200313120),
       (6, 0o111240010112100110134001110210022420300313140),
       (6, 0o311230040112100110121001110210022220300411140),
       (6, 0o111440010112400110121001110210032220300331140),
       (6, 0o311410040222300120111001210110032110300141140),
       (6, 0o211110020324400140141001210110013310300131140),
       (6, 0o111440010112100110134001110210032420300313140),
       (6, 0o111210010114400110144001110210023320200133120),
       (6, 0o111210010114400110144001110210023320400133130),
       (6, 0o111210010114400110144001110210023320300133140),
       (6, 0o222340020111100210141002110110041310400311130),
       (5, 0o112100010124000110410002230300013140),
       (6, 0o111330010114100110124001110410043230100413110),
       (6, 0o111330010114100110124001110410043230300413140),
       (6, 0o114210010412100130141003110410022330400111130),
       (6, 0o314210040114100110124003110410023230300113140),
       (6, 0o214130020233400120141003410110014310100431110)])
    (CycleCode.dead_cons dead0 <|
      CycleCode.dead_cons dead1 <|
      CycleCode.dead_cons dead2 <|
      CycleCode.dead_cons dead3 <|
      CycleCode.dead_cons dead6 <|
      CycleCode.dead_cons dead8 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S2N1.RA1226
