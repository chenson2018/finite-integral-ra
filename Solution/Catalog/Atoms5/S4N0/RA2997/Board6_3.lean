/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S4N0.RA2997.Board63c0
public import Solution.Catalog.Atoms5.S4N0.RA2997.Board63c1
public import Solution.Catalog.Atoms5.S4N0.RA2997.Board63c2
public import Solution.Catalog.Atoms5.S4N0.RA2997.Board63c3

/-!
# The chart 6_3 of $2997_{3013}$ is impossible

The chart `6_3` gives a shared frame (`Bounded2997.frames`) with one of the sixteen profiles
`SixThree.K m` (`SixThree.classify`), each of which is impossible by one of the boards
`Board63c0`, `Board63c1`, `Board63c2`, `Board63c3`.
-/

@[expose] public section

namespace RACatalog.S4N0.RA2997

open Cslib.RelationAlgebra Bounded Bounded2997

/-- The chart 6_3 is impossible. -/
theorem absent6_3 {X : Type} [Fintype X] {R : C.Rep X} {x : X}
    (chart : Chart R x 6 SixThree.g) : False := by
  classical
  obtain ⟨h⟩ := select R x chart
  obtain ⟨s⟩ := selectShared h SixThree.P (by decide +kernel)
  obtain ⟨_, ⟨F⟩⟩ := frames h s
  obtain ⟨m, hm⟩ := SixThree.classify F
  fin_cases m
  · exact pattern0 F hm
  · exact pattern1 F hm
  · exact pattern2 F hm
  · exact pattern3 F hm
  · exact pattern4 F hm
  · exact pattern5 F hm
  · exact pattern6 F hm
  · exact pattern7 F hm
  · exact pattern8 F hm
  · exact pattern9 F hm
  · exact pattern10 F hm
  · exact pattern11 F hm
  · exact pattern12 F hm
  · exact pattern13 F hm
  · exact pattern14 F hm
  · exact pattern15 F hm

end RACatalog.S4N0.RA2997
