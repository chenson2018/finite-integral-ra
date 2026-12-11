/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Theory.Bounded2997.ChartChecks
public import Solution.Theory.Bounded2997.SharedProfile
public import Solution.Theory.Bounded2997.Verdict

/-!
# The algebra $2997_{3013}$ has only small representations

The theory of the representations of $2997_{3013}$ is in the files of
`Solution.Theory.Bounded2997`: every point has five `c`-neighbours (`Bounded2997.Five`), at most
ten far points and at most 34 points (`Bounded2997.Far`); the graph of `c` on the far points has a
chart by a graph of a census (`Bounded2997.Scene`), which is excluded by its properties
(`Bounded2997.ChartChecks`) or by a board with a sketch frame (`Bounded2997.Sketch`) or with a
shared frame (`Bounded2997.SharedBoard`, `Bounded2997.SharedProfile`), or is one of a few hard
charts (`Bounded2997.Shells`, `Bounded2997.Cover`). With hard charts at every point, a
representation has 28, 30, 32 or 34 points, and trace certificates exclude each of these
(`Bounded2997.Verdict`). The census, the boards and the trace certificates are generated in
`Solution.Catalog.Atoms5.S4N0.RA2997`.
-/
