/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Catalog.Atoms5.S4N0.RA2997.Trace28.Data

/-!
# A pair check of the trace certificate of $2997_{3013}$ for 28 points

The four scores of a pair of points of the profiles `(7, 7, 8)` and `(7, 8, 7)` are at most
`4 * U` for every table of the pair (`Solution.Theory.TraceCertificate`). For each label, the
problem of the tables and the score as a polynomial with natural coefficients are given as
literals, which the check compares with `problem` and `split (compile ...)`.
-/

@[expose] public section

namespace RACatalog.S4N0.RA2997

open Cslib.RelationAlgebra Trace

/-- The problems and polynomials of the pair of profiles `(7, 7, 8)` and `(7, 8, 7)`. -/
def cases28_1 : List (Fin 5 × Problem × NPoly) := [
  (1, ⟨⟨1, 7, 8, 5, 7⟩, ⟨1, 7, 7, 5, 8⟩, ⟨⟨0, 1, 0, 0, 0⟩, ⟨1, 0, 1, 1, 1⟩, ⟨0, 1, 1, 1, 1⟩, ⟨0, 1,
      1, 1, 1⟩, ⟨0, 1, 1, 1, 1⟩⟩, ⟨⟨0, 1, 0, 0, 0⟩, ⟨1, 0, 7, 2, 7⟩, ⟨0, 7, 7, 2, 8⟩, ⟨0, 2, 2, 2,
      2⟩, ⟨0, 7, 7, 2, 7⟩⟩⟩,
    ⟨[(15022, .quad .c12 .c12), (14664, .quad .c11 .c24), (93157, .quad .c13 .c13),
        (90786, .quad .c11 .c34), (37850, .quad .c21 .c34), (31318, .quad .c14 .c24),
        (74421, .quad .c33 .c41), (54346, .quad .c31 .c44), (6837, .lin .c44),
        (15022, .quad .c21 .c21), (14664, .quad .c11 .c42), (93157, .quad .c31 .c31),
        (90786, .quad .c11 .c43), (37850, .quad .c12 .c43), (31318, .quad .c41 .c42),
        (74421, .quad .c33 .c14), (54346, .quad .c13 .c44), (15022, .quad .c21 .c21),
        (14664, .quad .c22 .c14), (93157, .quad .c23 .c23), (90786, .quad .c22 .c34),
        (37850, .quad .c12 .c34), (31318, .quad .c24 .c14), (74421, .quad .c33 .c42),
        (54346, .quad .c32 .c44), (15022, .quad .c12 .c12), (14664, .quad .c22 .c41),
        (93157, .quad .c32 .c32), (90786, .quad .c22 .c43), (37850, .quad .c21 .c43),
        (31318, .quad .c42 .c41), (74421, .quad .c33 .c24),
        (54346, .quad .c23 .c44)], [(103867, .lin .c24), (13253, .lin .c44),
        (15022, .quad .c11 .c22), (14664, .quad .c12 .c14), (93157, .quad .c11 .c33),
        (90786, .quad .c31 .c41), (37850, .quad .c14 .c23), (31318, .quad .c21 .c44),
        (74421, .quad .c31 .c34), (54346, .quad .c14 .c34), (83188, .lin .c21), (49584, .lin .c32),
        (34498, .lin .c42), (15022, .quad .c11 .c22), (14664, .quad .c21 .c41),
        (93157, .quad .c11 .c33), (90786, .quad .c13 .c14), (37850, .quad .c41 .c32),
        (31318, .quad .c12 .c44), (74421, .quad .c13 .c43), (54346, .quad .c41 .c43),
        (99005, .lin .c23), (15022, .quad .c22 .c11), (14664, .quad .c21 .c24),
        (93157, .quad .c22 .c33), (90786, .quad .c32 .c42), (37850, .quad .c24 .c13),
        (31318, .quad .c12 .c44), (74421, .quad .c32 .c34), (54346, .quad .c24 .c34),
        (15022, .quad .c22 .c11), (14664, .quad .c12 .c42), (93157, .quad .c22 .c33),
        (90786, .quad .c23 .c24), (37850, .quad .c42 .c31), (31318, .quad .c21 .c44),
        (74421, .quad .c23 .c43), (54346, .quad .c42 .c43)], 0, 112⟩),
  (2, ⟨⟨1, 7, 8, 5, 7⟩, ⟨1, 7, 7, 5, 8⟩, ⟨⟨0, 0, 1, 0, 0⟩, ⟨0, 1, 1, 1, 1⟩, ⟨1, 1, 0, 1, 1⟩, ⟨0, 1,
      1, 1, 1⟩, ⟨0, 1, 1, 1, 1⟩⟩, ⟨⟨0, 0, 1, 0, 0⟩, ⟨0, 7, 7, 2, 7⟩, ⟨1, 7, 0, 2, 8⟩, ⟨0, 2, 2, 2,
      2⟩, ⟨0, 7, 7, 2, 7⟩⟩⟩,
    ⟨[(15022, .quad .c12 .c12), (14664, .quad .c11 .c24), (93157, .quad .c13 .c13),
        (90786, .quad .c11 .c34), (37850, .quad .c21 .c34), (31318, .quad .c14 .c24),
        (74421, .quad .c33 .c41), (54346, .quad .c31 .c44), (83188, .lin .c11), (44708, .lin .c32),
        (42834, .lin .c42), (15022, .quad .c21 .c21), (14664, .quad .c11 .c42),
        (93157, .quad .c31 .c31), (90786, .quad .c11 .c43), (37850, .quad .c12 .c43),
        (31318, .quad .c41 .c42), (74421, .quad .c33 .c14), (54346, .quad .c13 .c44),
        (15022, .quad .c21 .c21), (14664, .quad .c22 .c14), (93157, .quad .c23 .c23),
        (90786, .quad .c22 .c34), (37850, .quad .c12 .c34), (31318, .quad .c24 .c14),
        (74421, .quad .c33 .c42), (54346, .quad .c32 .c44), (15022, .quad .c12 .c12),
        (14664, .quad .c22 .c41), (93157, .quad .c32 .c32), (90786, .quad .c22 .c43),
        (37850, .quad .c21 .c43), (31318, .quad .c42 .c41), (74421, .quad .c33 .c24),
        (54346, .quad .c23 .c44)], [(99005, .lin .c13), (15022, .quad .c11 .c22),
        (14664, .quad .c12 .c14), (93157, .quad .c11 .c33), (90786, .quad .c31 .c41),
        (37850, .quad .c14 .c23), (31318, .quad .c21 .c44), (74421, .quad .c31 .c34),
        (54346, .quad .c14 .c34), (149870, .lin .c33), (15022, .quad .c11 .c22),
        (14664, .quad .c21 .c41), (93157, .quad .c11 .c33), (90786, .quad .c13 .c14),
        (37850, .quad .c41 .c32), (31318, .quad .c12 .c44), (74421, .quad .c13 .c43),
        (54346, .quad .c41 .c43), (103867, .lin .c14), (13253, .lin .c44),
        (15022, .quad .c22 .c11), (14664, .quad .c21 .c24), (93157, .quad .c22 .c33),
        (90786, .quad .c32 .c42), (37850, .quad .c24 .c13), (31318, .quad .c12 .c44),
        (74421, .quad .c32 .c34), (54346, .quad .c24 .c34), (15022, .quad .c22 .c11),
        (14664, .quad .c12 .c42), (93157, .quad .c22 .c33), (90786, .quad .c23 .c24),
        (37850, .quad .c42 .c31), (31318, .quad .c21 .c44), (74421, .quad .c23 .c43),
        (54346, .quad .c42 .c43)], 0, 359208⟩),
  (3, ⟨⟨1, 7, 8, 5, 7⟩, ⟨1, 7, 7, 5, 8⟩, ⟨⟨0, 0, 0, 1, 0⟩, ⟨0, 1, 1, 2, 1⟩, ⟨0, 1, 1, 2, 1⟩, ⟨1, 2,
      2, 0, 0⟩, ⟨0, 1, 1, 0, 1⟩⟩, ⟨⟨0, 0, 0, 1, 0⟩, ⟨0, 7, 7, 2, 7⟩, ⟨0, 7, 7, 2, 8⟩, ⟨1, 2, 2, 0,
      0⟩, ⟨0, 7, 7, 0, 7⟩⟩⟩,
    ⟨[(99005, .lin .c12), (15022, .quad .c12 .c12), (14664, .quad .c11 .c24),
        (93157, .quad .c13 .c13), (90786, .quad .c11 .c34), (37850, .quad .c21 .c34),
        (31318, .quad .c14 .c24), (74421, .quad .c33 .c41), (54346, .quad .c31 .c44),
        (49584, .lin .c12), (149870, .lin .c23), (15022, .quad .c21 .c21),
        (14664, .quad .c11 .c42), (93157, .quad .c31 .c31), (90786, .quad .c11 .c43),
        (37850, .quad .c12 .c43), (31318, .quad .c41 .c42), (74421, .quad .c33 .c14),
        (54346, .quad .c13 .c44), (99005, .lin .c21), (15022, .quad .c21 .c21),
        (14664, .quad .c22 .c14), (93157, .quad .c23 .c23), (90786, .quad .c22 .c34),
        (37850, .quad .c12 .c34), (31318, .quad .c24 .c14), (74421, .quad .c33 .c42),
        (54346, .quad .c32 .c44), (15022, .quad .c12 .c12), (14664, .quad .c22 .c41),
        (93157, .quad .c32 .c32), (90786, .quad .c22 .c43), (37850, .quad .c21 .c43),
        (31318, .quad .c42 .c41), (74421, .quad .c33 .c24),
        (54346, .quad .c23 .c44)], [(103826, .lin .c44), (15022, .quad .c11 .c22),
        (14664, .quad .c12 .c14), (93157, .quad .c11 .c33), (90786, .quad .c31 .c41),
        (37850, .quad .c14 .c23), (31318, .quad .c21 .c44), (74421, .quad .c31 .c34),
        (54346, .quad .c14 .c34), (44708, .lin .c22), (196082, .lin .c44),
        (15022, .quad .c11 .c22), (14664, .quad .c21 .c41), (93157, .quad .c11 .c33),
        (90786, .quad .c13 .c14), (37850, .quad .c41 .c32), (31318, .quad .c12 .c44),
        (74421, .quad .c13 .c43), (54346, .quad .c41 .c43), (103826, .lin .c44),
        (15022, .quad .c22 .c11), (14664, .quad .c21 .c24), (93157, .quad .c22 .c33),
        (90786, .quad .c32 .c42), (37850, .quad .c24 .c13), (31318, .quad .c12 .c44),
        (74421, .quad .c32 .c34), (54346, .quad .c24 .c34), (15022, .quad .c22 .c11),
        (14664, .quad .c12 .c42), (93157, .quad .c22 .c33), (90786, .quad .c23 .c24),
        (37850, .quad .c42 .c31), (31318, .quad .c21 .c44), (74421, .quad .c23 .c43),
        (54346, .quad .c42 .c43)], 0, 112⟩),
  (4, ⟨⟨1, 7, 8, 5, 7⟩, ⟨1, 7, 7, 5, 8⟩, ⟨⟨0, 0, 0, 0, 1⟩, ⟨0, 1, 1, 1, 1⟩, ⟨0, 1, 1, 1, 1⟩, ⟨0, 1,
      1, 0, 2⟩, ⟨1, 1, 1, 1, 0⟩⟩, ⟨⟨0, 0, 0, 0, 1⟩, ⟨0, 7, 7, 2, 7⟩, ⟨0, 7, 7, 2, 8⟩, ⟨0, 2, 2, 0,
      3⟩, ⟨1, 7, 7, 3, 0⟩⟩⟩,
    ⟨[(103867, .lin .c21), (13253, .lin .c41), (103826, .lin .c43), (15022, .quad .c12 .c12),
        (14664, .quad .c11 .c24), (93157, .quad .c13 .c13), (90786, .quad .c11 .c34),
        (37850, .quad .c21 .c34), (31318, .quad .c14 .c24), (74421, .quad .c33 .c41),
        (54346, .quad .c31 .c44), (236814, .ind .c34 2), (34498, .lin .c12), (196082, .lin .c34),
        (15022, .quad .c21 .c21), (14664, .quad .c11 .c42), (93157, .quad .c31 .c31),
        (90786, .quad .c11 .c43), (37850, .quad .c12 .c43), (31318, .quad .c41 .c42),
        (74421, .quad .c33 .c14), (54346, .quad .c13 .c44), (1000000, .ind .c43 1),
        (361529, .ind .c43 2), (103867, .lin .c12), (13253, .lin .c42), (103826, .lin .c43),
        (15022, .quad .c21 .c21), (14664, .quad .c22 .c14), (93157, .quad .c23 .c23),
        (90786, .quad .c22 .c34), (37850, .quad .c12 .c34), (31318, .quad .c24 .c14),
        (74421, .quad .c33 .c42), (54346, .quad .c32 .c44), (236814, .ind .c34 2),
        (15022, .quad .c12 .c12), (14664, .quad .c22 .c41), (93157, .quad .c32 .c32),
        (90786, .quad .c22 .c43), (37850, .quad .c21 .c43), (31318, .quad .c42 .c41),
        (74421, .quad .c33 .c24), (54346, .quad .c23 .c44)], [(15022, .quad .c11 .c22),
        (14664, .quad .c12 .c14), (93157, .quad .c11 .c33), (90786, .quad .c31 .c41),
        (37850, .quad .c14 .c23), (31318, .quad .c21 .c44), (74421, .quad .c31 .c34),
        (54346, .quad .c14 .c34), (236814, .ind .c34 3), (6837, .lin .c14), (42834, .lin .c22),
        (15022, .quad .c11 .c22), (14664, .quad .c21 .c41), (93157, .quad .c11 .c33),
        (90786, .quad .c13 .c14), (37850, .quad .c41 .c32), (31318, .quad .c12 .c44),
        (74421, .quad .c13 .c43), (54346, .quad .c41 .c43), (694863, .ind .c43 3),
        (15022, .quad .c22 .c11), (14664, .quad .c21 .c24), (93157, .quad .c22 .c33),
        (90786, .quad .c32 .c42), (37850, .quad .c24 .c13), (31318, .quad .c12 .c44),
        (74421, .quad .c32 .c34), (54346, .quad .c24 .c34), (236814, .ind .c34 3),
        (15022, .quad .c22 .c11), (14664, .quad .c12 .c42), (93157, .quad .c22 .c33),
        (90786, .quad .c23 .c24), (37850, .quad .c42 .c31), (31318, .quad .c21 .c44),
        (74421, .quad .c23 .c43), (54346, .quad .c42 .c43)], 0, 1825373⟩)]

/-- The pair check of the profiles `(7, 7, 8)` and `(7, 8, 7)`. -/
theorem pair28_1 : pairCheck order28.lim order28.cert order28.U (7, 7, 8)
    (7, 8, 7) cases28_1 = true := by
  decide +kernel

end RACatalog.S4N0.RA2997
