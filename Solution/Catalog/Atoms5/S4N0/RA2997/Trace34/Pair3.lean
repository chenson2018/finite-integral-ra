/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S4N0.RA2997.Trace34.Data

/-!
# A pair check of the trace certificate of $2997_{3013}$ for 34 points

The four scores of a pair of points of the profiles `(8, 10, 10)` and `(10, 8, 10)` are at most
`4 * U` for every table of the pair (`Solution.Theory.TraceCertificate`). For each label, the
problem of the tables and the score as a polynomial with natural coefficients are given as
literals, which the check compares with `problem` and `split (compile ...)`.
-/

@[expose] public section

namespace RACatalog.S4N0.RA2997

open Cslib.RelationAlgebra Trace

/-- The problems and polynomials of the pair of profiles `(8, 10, 10)` and `(10, 8, 10)`. -/
def cases34_3 : List (Fin 5 × Problem × NPoly) := [
  (1, ⟨⟨1, 10, 8, 5, 10⟩, ⟨1, 8, 10, 5, 10⟩, ⟨⟨0, 1, 0, 0, 0⟩, ⟨1, 0, 1, 1, 1⟩, ⟨0, 1, 1, 1, 1⟩,
      ⟨0, 1, 1, 1, 1⟩, ⟨0, 1, 1, 1, 1⟩⟩, ⟨⟨0, 1, 0, 0, 0⟩, ⟨1, 0, 10, 2, 10⟩, ⟨0, 8, 8, 2, 8⟩, ⟨0,
      2, 2, 2, 2⟩, ⟨0, 8, 10, 2, 10⟩⟩⟩,
    ⟨[(1062928, .lin .c13), (609224, .lin .c14), (107845, .lin .c34), (152306, .quad .c11 .c24),
        (1788673, .quad .c13 .c13), (153218, .quad .c11 .c44), (649336, .quad .c21 .c33),
        (565140, .quad .c34 .c34), (152306, .quad .c11 .c42), (1788673, .quad .c31 .c31),
        (153218, .quad .c11 .c44), (649336, .quad .c12 .c33), (565140, .quad .c43 .c43),
        (152306, .quad .c22 .c14), (1788673, .quad .c23 .c23), (153218, .quad .c22 .c44),
        (649336, .quad .c12 .c33), (565140, .quad .c34 .c34), (736592, .lin .c22),
        (1427056, .lin .c31), (913836, .lin .c41), (152306, .quad .c22 .c41),
        (1788673, .quad .c32 .c32), (153218, .quad .c22 .c44), (649336, .quad .c21 .c33),
        (565140, .quad .c43 .c43)], [(736592, .lin .c12), (570725, .lin .c23), (304612, .lin .c24),
        (152306, .quad .c12 .c14), (1788673, .quad .c11 .c33), (153218, .quad .c41 .c41),
        (649336, .quad .c13 .c23), (565140, .quad .c33 .c44), (152306, .quad .c21 .c41),
        (1788673, .quad .c11 .c33), (153218, .quad .c14 .c14), (649336, .quad .c31 .c32),
        (565140, .quad .c33 .c44), (152306, .quad .c21 .c24), (1788673, .quad .c22 .c33),
        (153218, .quad .c42 .c42), (649336, .quad .c23 .c13), (565140, .quad .c33 .c44),
        (152306, .quad .c12 .c42), (1788673, .quad .c22 .c33), (153218, .quad .c24 .c24),
        (649336, .quad .c32 .c31), (565140, .quad .c33 .c44)], 0, 8990994⟩),
  (2, ⟨⟨1, 10, 8, 5, 10⟩, ⟨1, 8, 10, 5, 10⟩, ⟨⟨0, 0, 1, 0, 0⟩, ⟨0, 1, 1, 1, 1⟩, ⟨1, 1, 0, 1, 1⟩,
      ⟨0, 1, 1, 1, 1⟩, ⟨0, 1, 1, 1, 1⟩⟩, ⟨⟨0, 0, 1, 0, 0⟩, ⟨0, 8, 10, 2, 10⟩, ⟨1, 8, 0, 2, 8⟩, ⟨0,
      2, 2, 2, 2⟩, ⟨0, 8, 10, 2, 10⟩⟩⟩,
    ⟨[(736592, .lin .c11), (1427056, .lin .c23), (913836, .lin .c24), (152306, .quad .c11 .c24),
        (1788673, .quad .c13 .c13), (153218, .quad .c11 .c44), (649336, .quad .c21 .c33),
        (565140, .quad .c34 .c34), (152306, .quad .c11 .c42), (1788673, .quad .c31 .c31),
        (153218, .quad .c11 .c44), (649336, .quad .c12 .c33), (565140, .quad .c43 .c43),
        (152306, .quad .c22 .c14), (1788673, .quad .c23 .c23), (153218, .quad .c22 .c44),
        (649336, .quad .c12 .c33), (565140, .quad .c34 .c34), (1062928, .lin .c32),
        (609224, .lin .c42), (107845, .lin .c43), (152306, .quad .c22 .c41),
        (1788673, .quad .c32 .c32), (153218, .quad .c22 .c44), (649336, .quad .c21 .c33),
        (565140, .quad .c43 .c43)], [(152306, .quad .c12 .c14), (1788673, .quad .c11 .c33),
        (153218, .quad .c41 .c41), (649336, .quad .c13 .c23), (565140, .quad .c33 .c44),
        (152306, .quad .c21 .c41), (1788673, .quad .c11 .c33), (153218, .quad .c14 .c14),
        (649336, .quad .c31 .c32), (565140, .quad .c33 .c44), (152306, .quad .c21 .c24),
        (1788673, .quad .c22 .c33), (153218, .quad .c42 .c42), (649336, .quad .c23 .c13),
        (565140, .quad .c33 .c44), (736592, .lin .c12), (570725, .lin .c31), (304612, .lin .c41),
        (152306, .quad .c12 .c42), (1788673, .quad .c22 .c33), (153218, .quad .c24 .c24),
        (649336, .quad .c32 .c31), (565140, .quad .c33 .c44)], 0, 8990994⟩),
  (3, ⟨⟨1, 10, 8, 5, 10⟩, ⟨1, 8, 10, 5, 10⟩, ⟨⟨0, 0, 0, 1, 0⟩, ⟨0, 1, 1, 2, 1⟩, ⟨0, 1, 1, 2, 1⟩,
      ⟨1, 2, 2, 0, 0⟩, ⟨0, 1, 1, 0, 1⟩⟩, ⟨⟨0, 0, 0, 1, 0⟩, ⟨0, 8, 10, 2, 10⟩, ⟨0, 8, 8, 2, 8⟩, ⟨1,
      2, 2, 0, 0⟩, ⟨0, 8, 10, 0, 10⟩⟩⟩,
    ⟨[(570725, .lin .c21), (152306, .quad .c11 .c24), (1788673, .quad .c13 .c13),
        (153218, .quad .c11 .c44), (649336, .quad .c21 .c33), (565140, .quad .c34 .c34),
        (152306, .quad .c11 .c42), (1788673, .quad .c31 .c31), (153218, .quad .c11 .c44),
        (649336, .quad .c12 .c33), (565140, .quad .c43 .c43), (152306, .quad .c22 .c14),
        (1788673, .quad .c23 .c23), (153218, .quad .c22 .c44), (649336, .quad .c12 .c33),
        (565140, .quad .c34 .c34), (570725, .lin .c21), (152306, .quad .c22 .c41),
        (1788673, .quad .c32 .c32), (153218, .quad .c22 .c44), (649336, .quad .c21 .c33),
        (565140, .quad .c43 .c43)], [(1062928, .lin .c11), (1427056, .lin .c22),
        (1255102, .lin .c44), (152306, .quad .c12 .c14), (1788673, .quad .c11 .c33),
        (153218, .quad .c41 .c41), (649336, .quad .c13 .c23), (565140, .quad .c33 .c44),
        (152306, .quad .c21 .c41), (1788673, .quad .c11 .c33), (153218, .quad .c14 .c14),
        (649336, .quad .c31 .c32), (565140, .quad .c33 .c44), (152306, .quad .c21 .c24),
        (1788673, .quad .c22 .c33), (153218, .quad .c42 .c42), (649336, .quad .c23 .c13),
        (565140, .quad .c33 .c44), (1062928, .lin .c22), (1427056, .lin .c11),
        (1255102, .lin .c44), (152306, .quad .c12 .c42), (1788673, .quad .c22 .c33),
        (153218, .quad .c24 .c24), (649336, .quad .c32 .c31), (565140, .quad .c33 .c44)], 0, 68⟩),
  (4, ⟨⟨1, 10, 8, 5, 10⟩, ⟨1, 8, 10, 5, 10⟩, ⟨⟨0, 0, 0, 0, 1⟩, ⟨0, 1, 1, 1, 1⟩, ⟨0, 1, 1, 1, 1⟩,
      ⟨0, 1, 1, 0, 3⟩, ⟨1, 1, 1, 3, 0⟩⟩, ⟨⟨0, 0, 0, 0, 1⟩, ⟨0, 8, 10, 2, 10⟩, ⟨0, 8, 8, 2, 8⟩, ⟨0,
      2, 2, 0, 3⟩, ⟨1, 8, 10, 3, 0⟩⟩⟩,
    ⟨[(304612, .lin .c21), (1255102, .lin .c43), (152306, .quad .c11 .c24),
        (1788673, .quad .c13 .c13), (153218, .quad .c11 .c44), (649336, .quad .c21 .c33),
        (565140, .quad .c34 .c34), (152306, .quad .c11 .c42), (1788673, .quad .c31 .c31),
        (153218, .quad .c11 .c44), (649336, .quad .c12 .c33), (565140, .quad .c43 .c43),
        (152306, .quad .c22 .c14), (1788673, .quad .c23 .c23), (153218, .quad .c22 .c44),
        (649336, .quad .c12 .c33), (565140, .quad .c34 .c34), (304612, .lin .c21),
        (1255102, .lin .c34), (152306, .quad .c22 .c41), (1788673, .quad .c32 .c32),
        (153218, .quad .c22 .c44), (649336, .quad .c21 .c33),
        (565140, .quad .c43 .c43)], [(609224, .lin .c11), (107845, .lin .c31), (913836, .lin .c22),
        (152306, .quad .c12 .c14), (1788673, .quad .c11 .c33), (153218, .quad .c41 .c41),
        (649336, .quad .c13 .c23), (565140, .quad .c33 .c44), (152306, .quad .c21 .c41),
        (1788673, .quad .c11 .c33), (153218, .quad .c14 .c14), (649336, .quad .c31 .c32),
        (565140, .quad .c33 .c44), (152306, .quad .c21 .c24), (1788673, .quad .c22 .c33),
        (153218, .quad .c42 .c42), (649336, .quad .c23 .c13), (565140, .quad .c33 .c44),
        (609224, .lin .c22), (107845, .lin .c23), (913836, .lin .c11), (152306, .quad .c12 .c42),
        (1788673, .quad .c22 .c33), (153218, .quad .c24 .c24), (649336, .quad .c32 .c31),
        (565140, .quad .c33 .c44)], 0, 20000068⟩)]

/-- The pair check of the profiles `(8, 10, 10)` and `(10, 8, 10)`. -/
theorem pair34_3 : pairCheck order34.lim order34.cert order34.U (8, 10, 10)
    (10, 8, 10) cases34_3 = true := by
  decide +kernel

end RACatalog.S4N0.RA2997
