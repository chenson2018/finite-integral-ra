/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S4N0.RA2997.Trace32.Data

/-!
# A pair check of the trace certificate of $2997_{3013}$ for 32 points

The four scores of a pair of points of the profiles `(8, 9, 9)` and `(9, 8, 9)` are at most
`4 * U` for every table of the pair (`Solution.Theory.TraceCertificate`). For each label, the
problem of the tables and the score as a polynomial with natural coefficients are given as
literals, which the check compares with `problem` and `split (compile ...)`.
-/

@[expose] public section

namespace RACatalog.S4N0.RA2997

open Cslib.RelationAlgebra Trace

/-- The problems and polynomials of the pair of profiles `(8, 9, 9)` and `(9, 8, 9)`. -/
def cases32_7 : List (Fin 5 × Problem × NPoly) := [
  (1, ⟨⟨1, 9, 8, 5, 9⟩, ⟨1, 8, 9, 5, 9⟩, ⟨⟨0, 1, 0, 0, 0⟩, ⟨1, 0, 1, 1, 1⟩, ⟨0, 1, 1, 1, 1⟩, ⟨0, 1,
      1, 1, 1⟩, ⟨0, 1, 1, 1, 1⟩⟩, ⟨⟨0, 1, 0, 0, 0⟩, ⟨1, 0, 9, 2, 9⟩, ⟨0, 8, 8, 2, 8⟩, ⟨0, 2, 2, 2,
      2⟩, ⟨0, 8, 9, 2, 9⟩⟩⟩,
    ⟨[(675150, .lin .c13), (137766, .quad .c11 .c23), (908942, .quad .c13 .c13),
        (167686, .quad .c11 .c34), (41511, .quad .c11 .c44), (173918, .quad .c21 .c33),
        (284075, .quad .c14 .c33), (284904, .quad .c34 .c34), (137766, .quad .c11 .c32),
        (908942, .quad .c31 .c31), (167686, .quad .c11 .c43), (41511, .quad .c11 .c44),
        (173918, .quad .c12 .c33), (284075, .quad .c41 .c33), (284904, .quad .c43 .c43),
        (137766, .quad .c22 .c13), (908942, .quad .c23 .c23), (167686, .quad .c22 .c34),
        (41511, .quad .c22 .c44), (173918, .quad .c12 .c33), (284075, .quad .c24 .c33),
        (284904, .quad .c34 .c34), (841636, .lin .c31), (137766, .quad .c22 .c31),
        (908942, .quad .c32 .c32), (167686, .quad .c22 .c43), (41511, .quad .c22 .c44),
        (173918, .quad .c21 .c33), (284075, .quad .c42 .c33),
        (284904, .quad .c43 .c43)], [(759139, .lin .c24), (137766, .quad .c12 .c13),
        (908942, .quad .c11 .c33), (167686, .quad .c13 .c14), (41511, .quad .c41 .c41),
        (173918, .quad .c13 .c23), (284075, .quad .c31 .c34), (284904, .quad .c33 .c44),
        (137766, .quad .c21 .c31), (908942, .quad .c11 .c33), (167686, .quad .c31 .c41),
        (41511, .quad .c14 .c14), (173918, .quad .c31 .c32), (284075, .quad .c13 .c43),
        (284904, .quad .c33 .c44), (137766, .quad .c21 .c23), (908942, .quad .c22 .c33),
        (167686, .quad .c23 .c24), (41511, .quad .c42 .c42), (173918, .quad .c23 .c13),
        (284075, .quad .c32 .c34), (284904, .quad .c33 .c44), (798037, .lin .c42),
        (137766, .quad .c12 .c32), (908942, .quad .c22 .c33), (167686, .quad .c32 .c42),
        (41511, .quad .c24 .c24), (173918, .quad .c32 .c31), (284075, .quad .c23 .c43),
        (284904, .quad .c33 .c44)], 0, 726281⟩),
  (2, ⟨⟨1, 9, 8, 5, 9⟩, ⟨1, 8, 9, 5, 9⟩, ⟨⟨0, 0, 1, 0, 0⟩, ⟨0, 1, 1, 1, 1⟩, ⟨1, 1, 0, 1, 1⟩, ⟨0, 1,
      1, 1, 1⟩, ⟨0, 1, 1, 1, 1⟩⟩, ⟨⟨0, 0, 1, 0, 0⟩, ⟨0, 8, 9, 2, 9⟩, ⟨1, 8, 0, 2, 8⟩, ⟨0, 2, 2, 2,
      2⟩, ⟨0, 8, 9, 2, 9⟩⟩⟩,
    ⟨[(841636, .lin .c23), (137766, .quad .c11 .c23), (908942, .quad .c13 .c13),
        (167686, .quad .c11 .c34), (41511, .quad .c11 .c44), (173918, .quad .c21 .c33),
        (284075, .quad .c14 .c33), (284904, .quad .c34 .c34), (137766, .quad .c11 .c32),
        (908942, .quad .c31 .c31), (167686, .quad .c11 .c43), (41511, .quad .c11 .c44),
        (173918, .quad .c12 .c33), (284075, .quad .c41 .c33), (284904, .quad .c43 .c43),
        (137766, .quad .c22 .c13), (908942, .quad .c23 .c23), (167686, .quad .c22 .c34),
        (41511, .quad .c22 .c44), (173918, .quad .c12 .c33), (284075, .quad .c24 .c33),
        (284904, .quad .c34 .c34), (675150, .lin .c32), (137766, .quad .c22 .c31),
        (908942, .quad .c32 .c32), (167686, .quad .c22 .c43), (41511, .quad .c22 .c44),
        (173918, .quad .c21 .c33), (284075, .quad .c42 .c33),
        (284904, .quad .c43 .c43)], [(798037, .lin .c14), (137766, .quad .c12 .c13),
        (908942, .quad .c11 .c33), (167686, .quad .c13 .c14), (41511, .quad .c41 .c41),
        (173918, .quad .c13 .c23), (284075, .quad .c31 .c34), (284904, .quad .c33 .c44),
        (137766, .quad .c21 .c31), (908942, .quad .c11 .c33), (167686, .quad .c31 .c41),
        (41511, .quad .c14 .c14), (173918, .quad .c31 .c32), (284075, .quad .c13 .c43),
        (284904, .quad .c33 .c44), (137766, .quad .c21 .c23), (908942, .quad .c22 .c33),
        (167686, .quad .c23 .c24), (41511, .quad .c42 .c42), (173918, .quad .c23 .c13),
        (284075, .quad .c32 .c34), (284904, .quad .c33 .c44), (759139, .lin .c41),
        (137766, .quad .c12 .c32), (908942, .quad .c22 .c33), (167686, .quad .c32 .c42),
        (41511, .quad .c24 .c24), (173918, .quad .c32 .c31), (284075, .quad .c23 .c43),
        (284904, .quad .c33 .c44)], 0, 726281⟩),
  (3, ⟨⟨1, 9, 8, 5, 9⟩, ⟨1, 8, 9, 5, 9⟩, ⟨⟨0, 0, 0, 1, 0⟩, ⟨0, 1, 1, 2, 1⟩, ⟨0, 1, 1, 2, 1⟩, ⟨1, 2,
      2, 0, 0⟩, ⟨0, 1, 1, 0, 1⟩⟩, ⟨⟨0, 0, 0, 1, 0⟩, ⟨0, 8, 9, 2, 9⟩, ⟨0, 8, 8, 2, 8⟩, ⟨1, 2, 2, 0,
      0⟩, ⟨0, 8, 9, 0, 9⟩⟩⟩,
    ⟨[(137766, .quad .c11 .c23), (908942, .quad .c13 .c13), (167686, .quad .c11 .c34),
        (41511, .quad .c11 .c44), (173918, .quad .c21 .c33), (284075, .quad .c14 .c33),
        (284904, .quad .c34 .c34), (137766, .quad .c11 .c32), (908942, .quad .c31 .c31),
        (167686, .quad .c11 .c43), (41511, .quad .c11 .c44), (173918, .quad .c12 .c33),
        (284075, .quad .c41 .c33), (284904, .quad .c43 .c43), (137766, .quad .c22 .c13),
        (908942, .quad .c23 .c23), (167686, .quad .c22 .c34), (41511, .quad .c22 .c44),
        (173918, .quad .c12 .c33), (284075, .quad .c24 .c33), (284904, .quad .c34 .c34),
        (137766, .quad .c22 .c31), (908942, .quad .c32 .c32), (167686, .quad .c22 .c43),
        (41511, .quad .c22 .c44), (173918, .quad .c21 .c33), (284075, .quad .c42 .c33),
        (284904, .quad .c43 .c43)], [(675150, .lin .c11), (841636, .lin .c22), (394503, .lin .c44),
        (137766, .quad .c12 .c13), (908942, .quad .c11 .c33), (167686, .quad .c13 .c14),
        (41511, .quad .c41 .c41), (173918, .quad .c13 .c23), (284075, .quad .c31 .c34),
        (284904, .quad .c33 .c44), (137766, .quad .c21 .c31), (908942, .quad .c11 .c33),
        (167686, .quad .c31 .c41), (41511, .quad .c14 .c14), (173918, .quad .c31 .c32),
        (284075, .quad .c13 .c43), (284904, .quad .c33 .c44), (137766, .quad .c21 .c23),
        (908942, .quad .c22 .c33), (167686, .quad .c23 .c24), (41511, .quad .c42 .c42),
        (173918, .quad .c23 .c13), (284075, .quad .c32 .c34), (284904, .quad .c33 .c44),
        (675150, .lin .c22), (841636, .lin .c11), (394503, .lin .c44), (137766, .quad .c12 .c32),
        (908942, .quad .c22 .c33), (167686, .quad .c32 .c42), (41511, .quad .c24 .c24),
        (173918, .quad .c32 .c31), (284075, .quad .c23 .c43), (284904, .quad .c33 .c44)], 0, 224⟩),
  (4, ⟨⟨1, 9, 8, 5, 9⟩, ⟨1, 8, 9, 5, 9⟩, ⟨⟨0, 0, 0, 0, 1⟩, ⟨0, 1, 1, 1, 1⟩, ⟨0, 1, 1, 1, 1⟩, ⟨0, 1,
      1, 0, 2⟩, ⟨1, 1, 1, 2, 0⟩⟩, ⟨⟨0, 0, 0, 0, 1⟩, ⟨0, 8, 9, 2, 9⟩, ⟨0, 8, 8, 2, 8⟩, ⟨0, 2, 2, 0,
      3⟩, ⟨1, 8, 9, 3, 0⟩⟩⟩,
    ⟨[(759139, .lin .c21), (798037, .lin .c12), (394503, .lin .c43), (137766, .quad .c11 .c23),
        (908942, .quad .c13 .c13), (167686, .quad .c11 .c34), (41511, .quad .c11 .c44),
        (173918, .quad .c21 .c33), (284075, .quad .c14 .c33), (284904, .quad .c34 .c34),
        (2292886, .ind .c34 2), (137766, .quad .c11 .c32), (908942, .quad .c31 .c31),
        (167686, .quad .c11 .c43), (41511, .quad .c11 .c44), (173918, .quad .c12 .c33),
        (284075, .quad .c41 .c33), (284904, .quad .c43 .c43), (137766, .quad .c22 .c13),
        (908942, .quad .c23 .c23), (167686, .quad .c22 .c34), (41511, .quad .c22 .c44),
        (173918, .quad .c12 .c33), (284075, .quad .c24 .c33), (284904, .quad .c34 .c34),
        (759139, .lin .c21), (798037, .lin .c12), (394503, .lin .c34), (137766, .quad .c22 .c31),
        (908942, .quad .c32 .c32), (167686, .quad .c22 .c43), (41511, .quad .c22 .c44),
        (173918, .quad .c21 .c33), (284075, .quad .c42 .c33), (284904, .quad .c43 .c43),
        (2292886, .ind .c43 2)], [(137766, .quad .c12 .c13), (908942, .quad .c11 .c33),
        (167686, .quad .c13 .c14), (41511, .quad .c41 .c41), (173918, .quad .c13 .c23),
        (284075, .quad .c31 .c34), (284904, .quad .c33 .c44), (1146443, .ind .c34 3),
        (137766, .quad .c21 .c31), (908942, .quad .c11 .c33), (167686, .quad .c31 .c41),
        (41511, .quad .c14 .c14), (173918, .quad .c31 .c32), (284075, .quad .c13 .c43),
        (284904, .quad .c33 .c44), (137766, .quad .c21 .c23), (908942, .quad .c22 .c33),
        (167686, .quad .c23 .c24), (41511, .quad .c42 .c42), (173918, .quad .c23 .c13),
        (284075, .quad .c32 .c34), (284904, .quad .c33 .c44), (137766, .quad .c12 .c32),
        (908942, .quad .c22 .c33), (167686, .quad .c32 .c42), (41511, .quad .c24 .c24),
        (173918, .quad .c32 .c31), (284075, .quad .c23 .c43), (284904, .quad .c33 .c44),
        (1146443, .ind .c43 3)], 0, 20000224⟩)]

/-- The pair check of the profiles `(8, 9, 9)` and `(9, 8, 9)`. -/
theorem pair32_7 : pairCheck order32.lim order32.cert order32.U (8, 9, 9)
    (9, 8, 9) cases32_7 = true := by
  decide +kernel

end RACatalog.S4N0.RA2997
