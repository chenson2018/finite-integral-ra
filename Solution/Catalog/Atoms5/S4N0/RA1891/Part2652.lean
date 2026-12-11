/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S4N0.RA1891.Base
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1522
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2437
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2498
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2613
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2633
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2635
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2640
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2651
public import Solution.Theory.Chunks9

/-!
# The refutation of $1891_{3013}$, part 2652
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S4N0.RA1891

open Cslib.RelationAlgebra

/-- The lemmas of part 2652. -/
def lemmas2652 : List CycleCode.ChunkLemma :=
  [⟨8, 0o321443130133444210344321330144343410341444430313434430314231130, 0, 1, 1, 2,
    [0x00451286370, 0x11173402681, 0x21325138670, 0x30075402618, 0x41062074318, 0x51131062487,
    0x61300048365, 0x70300058243, 0x80025674318, 0x91135642780], [0, 1, 2, 0, 3, 2, 4, 5, 6, 7, 8,
    9]⟩]

/-- The networks of the lemmas of part 2652 are well formed and occur in no representation. -/
theorem dead2652 : ∀ p ∈ lemmas2652.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunkW _
    (auts := auts)
    (prev :=
      [lemmas1522.map (fun l => (l.n, l.code)),
       lemmas2437.map (fun l => (l.n, l.code)),
       lemmas2498.map (fun l => (l.n, l.code)),
       lemmas2613.map (fun l => (l.n, l.code)),
       lemmas2633.map (fun l => (l.n, l.code)),
       lemmas2635.map (fun l => (l.n, l.code)),
       lemmas2640.map (fun l => (l.n, l.code)),
       lemmas2651.map (fun l => (l.n, l.code))])
    (refs :=
      [(0, 4), (4, 25), (0, 8), (6, 11), (5, 9), (4, 24), (2, 0), (3, 4), (1, 24), (7, 0)])
    (imports :=
      [(8, 0o341142230324433430243411220222114420334443230412342340123114110),
       (8, 0o311342430114423110434131140131434310324444330132211210243344320),
       (8, 0o344233130432122440323444330243122220221313420433243240112411310),
       (8, 0o211433220324132130343421230143144410432313440413343340222212120),
       (8, 0o334443330133444310141414310134443410131441310333444330234141320),
       (8, 0o314413330434324140314114330341444130343134430113211410434143140),
       (5, 0o114400010334000130430004340100044310), (5, 0o143400010344000430430003440100044310),
       (8, 0o444433340123433410333414230143343310144343410443343440233134420),
       (8, 0o341433130143242410434331440313443330341324130413433440112341110)])
    (CycleCode.dead_cons dead1522 <|
      CycleCode.dead_cons dead2437 <|
      CycleCode.dead_cons dead2498 <|
      CycleCode.dead_cons dead2613 <|
      CycleCode.dead_cons dead2633 <|
      CycleCode.dead_cons dead2635 <|
      CycleCode.dead_cons dead2640 <|
      CycleCode.dead_cons dead2651 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S4N0.RA1891
