/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S4N0.RA2997.Trace34.Data

/-!
# A pair check of the trace certificate of $2997_{3013}$ for 34 points

The four scores of a pair of points of the profiles `(9, 10, 9)` and `(10, 10, 8)` are at most
`4 * U` for every table of the pair (`Solution.Theory.TraceCertificate`). For each label, the
problem of the tables and the score as a polynomial with natural coefficients are given as
literals, which the check compares with `problem` and `split (compile ...)`.
-/

@[expose] public section

namespace RACatalog.S4N0.RA2997

open Cslib.RelationAlgebra Trace

/-- The problems and polynomials of the pair of profiles `(9, 10, 9)` and `(10, 10, 8)`. -/
def cases34_11 : List (Fin 5 × Problem × NPoly) := [
  (1, ⟨⟨1, 10, 10, 5, 8⟩, ⟨1, 9, 10, 5, 9⟩, ⟨⟨0, 1, 0, 0, 0⟩, ⟨1, 0, 1, 1, 1⟩, ⟨0, 1, 1, 1, 1⟩, ⟨0,
      1, 1, 1, 1⟩, ⟨0, 1, 1, 1, 1⟩⟩, ⟨⟨0, 1, 0, 0, 0⟩, ⟨1, 0, 10, 2, 9⟩, ⟨0, 9, 10, 2, 9⟩, ⟨0, 2,
      2, 2, 2⟩, ⟨0, 8, 8, 2, 8⟩⟩⟩,
    ⟨[(313938, .lin .c22), (1206516, .lin .c13), (642925, .lin .c14), (152306, .quad .c11 .c24),
        (1788673, .quad .c13 .c13), (153218, .quad .c11 .c44), (649336, .quad .c21 .c33),
        (565140, .quad .c34 .c34), (1182276, .lin .c31), (609224, .lin .c41),
        (152306, .quad .c11 .c42), (1788673, .quad .c31 .c31), (153218, .quad .c11 .c44),
        (649336, .quad .c12 .c33), (565140, .quad .c43 .c43), (152306, .quad .c22 .c14),
        (1788673, .quad .c23 .c23), (153218, .quad .c22 .c44), (649336, .quad .c12 .c33),
        (565140, .quad .c34 .c34), (654693, .lin .c22), (152306, .quad .c22 .c41),
        (1788673, .quad .c32 .c32), (153218, .quad .c22 .c44), (649336, .quad .c21 .c33),
        (565140, .quad .c43 .c43)], [(699440, .lin .c12), (259447, .lin .c23), (71653, .lin .c24),
        (152306, .quad .c12 .c14), (1788673, .quad .c11 .c33), (153218, .quad .c41 .c41),
        (649336, .quad .c13 .c23), (565140, .quad .c33 .c44), (654693, .lin .c21),
        (152306, .quad .c21 .c41), (1788673, .quad .c11 .c33), (153218, .quad .c14 .c14),
        (649336, .quad .c31 .c32), (565140, .quad .c33 .c44), (152306, .quad .c21 .c24),
        (1788673, .quad .c22 .c33), (153218, .quad .c42 .c42), (649336, .quad .c23 .c13),
        (565140, .quad .c33 .c44), (152306, .quad .c12 .c42), (1788673, .quad .c22 .c33),
        (153218, .quad .c24 .c24), (649336, .quad .c32 .c31),
        (565140, .quad .c33 .c44)], 0, 9501944⟩),
  (2, ⟨⟨1, 10, 10, 5, 8⟩, ⟨1, 9, 10, 5, 9⟩, ⟨⟨0, 0, 1, 0, 0⟩, ⟨0, 1, 1, 1, 1⟩, ⟨1, 1, 0, 1, 1⟩, ⟨0,
      1, 1, 1, 1⟩, ⟨0, 1, 1, 1, 1⟩⟩, ⟨⟨0, 0, 1, 0, 0⟩, ⟨0, 9, 10, 2, 9⟩, ⟨1, 9, 0, 2, 9⟩, ⟨0, 2, 2,
      2, 2⟩, ⟨0, 8, 8, 2, 8⟩⟩⟩,
    ⟨[(699440, .lin .c11), (1262244, .lin .c23), (761530, .lin .c24), (152306, .quad .c11 .c24),
        (1788673, .quad .c13 .c13), (153218, .quad .c11 .c44), (649336, .quad .c21 .c33),
        (565140, .quad .c34 .c34), (654693, .lin .c11), (152306, .quad .c11 .c42),
        (1788673, .quad .c31 .c31), (153218, .quad .c11 .c44), (649336, .quad .c12 .c33),
        (565140, .quad .c43 .c43), (152306, .quad .c22 .c14), (1788673, .quad .c23 .c23),
        (153218, .quad .c22 .c44), (649336, .quad .c12 .c33), (565140, .quad .c34 .c34),
        (1182276, .lin .c32), (609224, .lin .c42), (152306, .quad .c22 .c41),
        (1788673, .quad .c32 .c32), (153218, .quad .c22 .c44), (649336, .quad .c21 .c33),
        (565140, .quad .c43 .c43)], [(313938, .lin .c21), (152306, .quad .c12 .c14),
        (1788673, .quad .c11 .c33), (153218, .quad .c41 .c41), (649336, .quad .c13 .c23),
        (565140, .quad .c33 .c44), (152306, .quad .c21 .c41), (1788673, .quad .c11 .c33),
        (153218, .quad .c14 .c14), (649336, .quad .c31 .c32), (565140, .quad .c33 .c44),
        (152306, .quad .c21 .c24), (1788673, .quad .c22 .c33), (153218, .quad .c42 .c42),
        (649336, .quad .c23 .c13), (565140, .quad .c33 .c44), (654693, .lin .c12),
        (152306, .quad .c12 .c42), (1788673, .quad .c22 .c33), (153218, .quad .c24 .c24),
        (649336, .quad .c32 .c31), (565140, .quad .c33 .c44)], 0, 13834661⟩),
  (3, ⟨⟨1, 10, 10, 5, 8⟩, ⟨1, 9, 10, 5, 9⟩, ⟨⟨0, 0, 0, 1, 0⟩, ⟨0, 1, 1, 2, 1⟩, ⟨0, 1, 1, 2, 1⟩, ⟨1,
      2, 2, 0, 0⟩, ⟨0, 1, 1, 0, 1⟩⟩, ⟨⟨0, 0, 0, 1, 0⟩, ⟨0, 9, 10, 2, 9⟩, ⟨0, 9, 10, 2, 9⟩, ⟨1, 2,
      2, 0, 0⟩, ⟨0, 8, 8, 0, 8⟩⟩⟩,
    ⟨[(259447, .lin .c21), (152306, .quad .c11 .c24), (1788673, .quad .c13 .c13),
        (153218, .quad .c11 .c44), (649336, .quad .c21 .c33), (565140, .quad .c34 .c34),
        (152306, .quad .c11 .c42), (1788673, .quad .c31 .c31), (153218, .quad .c11 .c44),
        (649336, .quad .c12 .c33), (565140, .quad .c43 .c43), (152306, .quad .c22 .c14),
        (1788673, .quad .c23 .c23), (153218, .quad .c22 .c44), (649336, .quad .c12 .c33),
        (565140, .quad .c34 .c34), (152306, .quad .c22 .c41), (1788673, .quad .c32 .c32),
        (153218, .quad .c22 .c44), (649336, .quad .c21 .c33),
        (565140, .quad .c43 .c43)], [(1206516, .lin .c11), (1262244, .lin .c22),
        (1250898, .lin .c44), (152306, .quad .c12 .c14), (1788673, .quad .c11 .c33),
        (153218, .quad .c41 .c41), (649336, .quad .c13 .c23), (565140, .quad .c33 .c44),
        (1182276, .lin .c11), (631199, .lin .c44), (152306, .quad .c21 .c41),
        (1788673, .quad .c11 .c33), (153218, .quad .c14 .c14), (649336, .quad .c31 .c32),
        (565140, .quad .c33 .c44), (152306, .quad .c21 .c24), (1788673, .quad .c22 .c33),
        (153218, .quad .c42 .c42), (649336, .quad .c23 .c13), (565140, .quad .c33 .c44),
        (1182276, .lin .c22), (631199, .lin .c44), (152306, .quad .c12 .c42),
        (1788673, .quad .c22 .c33), (153218, .quad .c24 .c24), (649336, .quad .c32 .c31),
        (565140, .quad .c33 .c44)], 0, 68⟩),
  (4, ⟨⟨1, 10, 10, 5, 8⟩, ⟨1, 9, 10, 5, 9⟩, ⟨⟨0, 0, 0, 0, 1⟩, ⟨0, 1, 1, 1, 1⟩, ⟨0, 1, 1, 1, 1⟩, ⟨0,
      1, 1, 0, 2⟩, ⟨1, 1, 1, 2, 0⟩⟩, ⟨⟨0, 0, 0, 0, 1⟩, ⟨0, 9, 10, 2, 9⟩, ⟨0, 9, 10, 2, 9⟩, ⟨0, 2,
      2, 0, 3⟩, ⟨1, 8, 8, 3, 0⟩⟩⟩,
    ⟨[(71653, .lin .c21), (1250898, .lin .c43), (152306, .quad .c11 .c24),
        (1788673, .quad .c13 .c13), (153218, .quad .c11 .c44), (649336, .quad .c21 .c33),
        (565140, .quad .c34 .c34), (1565927, .ind .c34 2), (631199, .lin .c34),
        (152306, .quad .c11 .c42), (1788673, .quad .c31 .c31), (153218, .quad .c11 .c44),
        (649336, .quad .c12 .c33), (565140, .quad .c43 .c43), (523282, .ind .c43 2),
        (152306, .quad .c22 .c14), (1788673, .quad .c23 .c23), (153218, .quad .c22 .c44),
        (649336, .quad .c12 .c33), (565140, .quad .c34 .c34), (631199, .lin .c34),
        (152306, .quad .c22 .c41), (1788673, .quad .c32 .c32), (153218, .quad .c22 .c44),
        (649336, .quad .c21 .c33), (565140, .quad .c43 .c43),
        (523282, .ind .c43 2)], [(642925, .lin .c11), (761530, .lin .c22),
        (152306, .quad .c12 .c14), (1788673, .quad .c11 .c33), (153218, .quad .c41 .c41),
        (649336, .quad .c13 .c23), (565140, .quad .c33 .c44), (782963, .ind .c34 3),
        (609224, .lin .c11), (152306, .quad .c21 .c41), (1788673, .quad .c11 .c33),
        (153218, .quad .c14 .c14), (649336, .quad .c31 .c32), (565140, .quad .c33 .c44),
        (523282, .ind .c43 3), (152306, .quad .c21 .c24), (1788673, .quad .c22 .c33),
        (153218, .quad .c42 .c42), (649336, .quad .c23 .c13), (565140, .quad .c33 .c44),
        (609224, .lin .c22), (152306, .quad .c12 .c42), (1788673, .quad .c22 .c33),
        (153218, .quad .c24 .c24), (649336, .quad .c32 .c31), (565140, .quad .c33 .c44),
        (523282, .ind .c43 3)], 0, 19319976⟩)]

/-- The pair check of the profiles `(9, 10, 9)` and `(10, 10, 8)`. -/
theorem pair34_11 : pairCheck order34.lim order34.cert order34.U (9, 10, 9)
    (10, 10, 8) cases34_11 = true := by
  decide +kernel

end RACatalog.S4N0.RA2997
