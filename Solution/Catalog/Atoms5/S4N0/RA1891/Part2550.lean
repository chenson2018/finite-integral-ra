/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S4N0.RA1891.Base
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1265
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1414
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1600
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2544
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2547
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2549

/-!
# The refutation of $1891_{3013}$, part 2550
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S4N0.RA1891

open Cslib.RelationAlgebra

/-- The lemmas of part 2550. -/
def lemmas2550 : List CycleCode.ChunkLemma :=
  [⟨7, 0o344314030434140440334304330411034340410114140304431130, 0, 1, 2, 1, [0o01554762301,
    0o10452674310, 0o20774256103, 0o31143510672, 0o40042051367, 0o50154203176, 0o60164231075,
    0o70530725416], [0, 1, 2, 3, 4, 5, 6, 7]⟩]

/-- The networks of the lemmas of part 2550 are well formed and occur in no representation. -/
theorem dead2550 : ∀ p ∈ lemmas2550.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunk _
    (auts := auts)
    (prev :=
      [lemmas1265.map (fun l => (l.n, l.code)),
       lemmas1414.map (fun l => (l.n, l.code)),
       lemmas1600.map (fun l => (l.n, l.code)),
       lemmas2544.map (fun l => (l.n, l.code)),
       lemmas2547.map (fun l => (l.n, l.code)),
       lemmas2549.map (fun l => (l.n, l.code))])
    (refs :=
      [(4, 0), (2, 21), (3, 7), (3, 2), (0, 15), (1, 9), (3, 3), (5, 0)])
    (imports :=
      [(8, 0o324343130134443210212214320433134140313442330113423110413113140),
       (8, 0o432431440313441330244142120221243420343344230111411410341423130),
       (8, 0o114412310344433130434144440314344330144144110312314430133434110),
       (8, 0o433432440411343340134333110411341340321334130342431230143331410),
       (8, 0o334434130144432310431424440133244310111341310424343140212221220),
       (8, 0o444312340333424430144234310132433410124144310112222210234344120),
       (8, 0o434144340334314330441344340113314410311431130244133120434431440),
       (8, 0o134331410214334320342144130434334440413332340441314140144433410)])
    (CycleCode.dead_cons dead1265 <|
      CycleCode.dead_cons dead1414 <|
      CycleCode.dead_cons dead1600 <|
      CycleCode.dead_cons dead2544 <|
      CycleCode.dead_cons dead2547 <|
      CycleCode.dead_cons dead2549 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S4N0.RA1891
