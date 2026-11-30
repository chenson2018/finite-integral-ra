/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S2N1.RA1226.Base
public import Solution.Catalog.Atoms5.S2N1.RA1226.Part1
public import Solution.Catalog.Atoms5.S2N1.RA1226.Part2
public import Solution.Catalog.Atoms5.S2N1.RA1226.Part3
public import Solution.Catalog.Atoms5.S2N1.RA1226.Part4
public import Solution.Catalog.Atoms5.S2N1.RA1226.Part8
public import Solution.Catalog.Atoms5.S2N1.RA1226.Part9
public import Solution.Catalog.Atoms5.S2N1.RA1226.Part10

/-!
# The refutation of $1226_{1316}$, part 11
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S2N1.RA1226

open Cslib.RelationAlgebra

/-- The lemmas of part 11. -/
def lemmas11 : List CycleCode.ChunkLemma :=
  [⟨5, 0o411100030311000140310001140100011110, 0, 1, 2, 2, [0o00100231054, 0o10100214053,
    0o20400251043, 0o30100241053, 0o40100214053, 0o50100241053, 0o60100314052, 0o70400154023,
    0o100100001452, 0o110400052143, 0o120100241053, 0o130100214053], [0, 1, 2, 3, 4, 5, 6, 7, 8,
    9, 8, 10, 11, 8]⟩,
   ⟨5, 0o331100040113000410310001140100014110, 0, 1, 2, 2, [0o140100321054, 0o150100321054,
    0o160100321054, 0o170100321054, 0o160100230154, 0o170100230154, 0o200400051032], [0, 1, 2, 3,
    4, 5, 6, 6, 6]⟩]

/-- The networks of the lemmas of part 11 are well formed and occur in no representation. -/
theorem dead11 : ∀ p ∈ lemmas11.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunk _
    (auts := auts)
    (prev :=
      [lemmas1.map (fun l => (l.n, l.code)),
       lemmas2.map (fun l => (l.n, l.code)),
       lemmas3.map (fun l => (l.n, l.code)),
       lemmas4.map (fun l => (l.n, l.code)),
       lemmas8.map (fun l => (l.n, l.code)),
       lemmas9.map (fun l => (l.n, l.code)),
       lemmas10.map (fun l => (l.n, l.code))])
    (refs :=
      [(4, 3), (6, 0), (2, 6), (6, 2), (6, 4), (6, 5), (4, 4), (0, 6), (1, 0), (6, 1), (6, 3),
       (3, 5), (6, 6), (6, 8), (6, 7), (6, 9), (5, 2)])
    (imports :=
      [(6, 0o431210030112300410121001110210022220200141120),
       (6, 0o311240040112100110134001110210022420200313120),
       (6, 0o231140020223200420111001210110014110400321130),
       (6, 0o131240010112400410121001110210022220300331140),
       (6, 0o311240040112100110134001110210022420300313140),
       (6, 0o131240010114400410121001110210023220300331140),
       (6, 0o131230010112400410121001110210022220300431140),
       (6, 0o211410020423200130114001210110034110400123130),
       (5, 0o112100010124000110410002230300013140),
       (6, 0o211110020324400140314001240110013110400133130),
       (6, 0o131440010112400410121001110210032220300331140),
       (6, 0o311440040112100110134001110210032420300313140),
       (6, 0o113240010312400140121004110210022220200331120),
       (6, 0o113240010312400140121004110210022220300331140),
       (6, 0o113440010312400140121004110210032220200331120),
       (6, 0o113440010312400140121004110210032220300331140),
       (5, 0o223300020114000210410004130100043110)])
    (CycleCode.dead_cons dead1 <|
      CycleCode.dead_cons dead2 <|
      CycleCode.dead_cons dead3 <|
      CycleCode.dead_cons dead4 <|
      CycleCode.dead_cons dead8 <|
      CycleCode.dead_cons dead9 <|
      CycleCode.dead_cons dead10 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S2N1.RA1226
