/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S4N0.RA1891.Base
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part170
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1689
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1712
public import Solution.Catalog.Atoms5.S4N0.RA1891.Part1815

/-!
# The refutation of $1891_{3013}$, part 1816
-/

set_option maxRecDepth 100000

@[expose] public section

namespace RACatalog.S4N0.RA1891

open Cslib.RelationAlgebra

/-- The lemmas of part 1816. -/
def lemmas1816 : List CycleCode.ChunkLemma :=
  [⟨7, 0o431431040331140330134401310424041340430314240101444310, 0, 1, 2, 3, [0o01404273651,
    0o11162315074, 0o20015304627, 0o31163425170], [0, 1, 2, 3]⟩]

/-- The networks of the lemmas of part 1816 are well formed and occur in no representation. -/
theorem dead1816 : ∀ p ∈ lemmas1816.map (fun l => (l.n, l.code)), code.Good p :=
  IntegralAtom.dead_of_checkChunk _
    (auts := auts)
    (prev :=
      [lemmas170.map (fun l => (l.n, l.code)),
       lemmas1689.map (fun l => (l.n, l.code)),
       lemmas1712.map (fun l => (l.n, l.code)),
       lemmas1815.map (fun l => (l.n, l.code))])
    (refs :=
      [(2, 10), (0, 14), (1, 25), (3, 0)])
    (imports :=
      [(8, 0o342313130411443440133132110212431320142143110343412430113342410),
       (8, 0o314312430331414130243214320114331410324143130232124220144134310),
       (8, 0o121434310343412230411421440413243140331341130444143340132221410),
       (8, 0o143343110134213410443333340134434410113423310413134140213343120)])
    (CycleCode.dead_cons dead170 <|
      CycleCode.dead_cons dead1689 <|
      CycleCode.dead_cons dead1712 <|
      CycleCode.dead_cons dead1815 <|
      CycleCode.dead_nil)
    (by decide +kernel)

end RACatalog.S4N0.RA1891
