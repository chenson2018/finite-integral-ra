/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S4N0.RA1891.Base
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1588
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1881
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1989
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2242
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2598
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part2608

/-!
# The refutation of $1891_{3013}$, part 2609
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S4N0.RA1891

open Cslib.RelationAlgebra

/-- The lemmas of part 2609. -/
def lemmas2609 : List CycleCode.ChunkLemma :=
  [⟨7, 0o133134010333440330411403340443013140330341430104443310, 0, 1, 3, 2, [0o01146250173,
    0o10052106437, 0o20056104237, 0o31142310675, 0o41214053726, 0o50224130765, 0o60025461037,
    0o71465170243], [0, 1, 2, 3, 4, 5, 6, 7]⟩]

/-- The networks of the lemmas of part 2609 are well formed and occur in no representation. -/
theorem dead2609 : ∀ p ∈ lemmas2609.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunk _
    (auts := auts)
    (prev :=
      [lemmas1588.map (fun l => (l.n, l.code)),
       lemmas1881.map (fun l => (l.n, l.code)),
       lemmas1989.map (fun l => (l.n, l.code)),
       lemmas2242.map (fun l => (l.n, l.code)),
       lemmas2598.map (fun l => (l.n, l.code)),
       lemmas2608.map (fun l => (l.n, l.code))])
    (refs :=
      [(5, 0), (1, 5), (5, 1), (2, 13), (3, 28), (4, 7), (5, 2), (0, 24)])
    (imports :=
      [(8, 0o414313340113444110444134140331433430144144310233411420134344310),
       (8, 0o344133430331141430131424310443311340333311430443443340141233410),
       (8, 0o144333110343133430113424410433333140144313310413343440213234120),
       (8, 0o131341410344124330344141430142334410343414430411212440144433110),
       (8, 0o113324410343314130344433430414133440134234110244144320144314410),
       (8, 0o134321310144133310412344440323334130344212230311333430133434110),
       (8, 0o311334230314431130314441130343334130142344410334343430221432320),
       (8, 0o144314410313444430214134120421333140434144240134411310344334330)])
    (CycleCode.dead_cons dead1588 <|
      CycleCode.dead_cons dead1881 <|
      CycleCode.dead_cons dead1989 <|
      CycleCode.dead_cons dead2242 <|
      CycleCode.dead_cons dead2598 <|
      CycleCode.dead_cons dead2608 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S4N0.RA1891
