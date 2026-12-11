/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S4N0.RA1891.Base
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1788
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1798
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1800
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1801
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1805
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1806

/-!
# The refutation of $1891_{3013}$, part 1807
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S4N0.RA1891

open Cslib.RelationAlgebra

/-- The lemmas of part 1807. -/
def lemmas1807 : List CycleCode.ChunkLemma :=
  [⟨6, 0o311340030114300110333001130440034340100433410, 0, 1, 2, 3, [0o00204532610,
    0o10606254310, 0o21606534201, 0o30105204361, 0o40205423601, 0o50002513406], [0, 1, 2, 3, 4,
    5]⟩]

/-- The networks of the lemmas of part 1807 are well formed and occur in no representation. -/
theorem dead1807 : ∀ p ∈ lemmas1807.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunk _
    (auts := auts)
    (prev :=
      [lemmas1788.map (fun l => (l.n, l.code)),
       lemmas1798.map (fun l => (l.n, l.code)),
       lemmas1800.map (fun l => (l.n, l.code)),
       lemmas1801.map (fun l => (l.n, l.code)),
       lemmas1805.map (fun l => (l.n, l.code)),
       lemmas1806.map (fun l => (l.n, l.code))])
    (refs :=
      [(2, 0), (3, 0), (4, 0), (1, 1), (5, 2), (0, 21)])
    (imports :=
      [(7, 0o311343030112340110313301130144032110320433430103434210),
       (7, 0o143132010113440410313403130143013110330343430102443310),
       (7, 0o224124020141340210144404410143011410330234430104443310),
       (7, 0o143143010413140440332103130134013310230412320303414330),
       (7, 0o311243030113340110344401130133023410230434320103443310),
       (7, 0o143144010313440430341303130131013410330441330204431320)])
    (CycleCode.dead_cons dead1788 <|
      CycleCode.dead_cons dead1798 <|
      CycleCode.dead_cons dead1800 <|
      CycleCode.dead_cons dead1801 <|
      CycleCode.dead_cons dead1805 <|
      CycleCode.dead_cons dead1806 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S4N0.RA1891
