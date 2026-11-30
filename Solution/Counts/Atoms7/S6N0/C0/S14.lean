/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module

public import Solution.Counts.Atoms7.S6N0.C0.Actions

/-! Generated identity-class certificate for the product-row count. -/

set_option linter.style.longLine false
set_option maxRecDepth 100000
set_option Elab.async false

@[expose] public section

namespace RACert.S6N0.C0.S14

open RACert RACert.Problem

theorem cover7597 : P.CoversSplit 26 10 7597 0 :=
  coversSplit check rows (by decide) (by decide) (xs := [923]) (by decide +kernel)

theorem h7597 : P.leaf 36 7597 = 0 := by
  apply leaf_of_rowSum (k := 26) (d := 10) (H := 7597) rows (by decide) (by decide)
  apply rowSum_sparse (b := 20) (m := 6) (d := 10) (H := 7597) (weight := fun _ => 1) (xs := []) check rows elimOK (by decide) (by decide) cover7597 (by decide) (by decide) (by decide +kernel)
  decide +kernel

theorem cover7598 : P.CoversSplit 26 10 7598 0 :=
  coversSplit check rows (by decide) (by decide) (xs := [923]) (by decide +kernel)

theorem h7598 : P.leaf 36 7598 = 0 := by
  apply leaf_of_rowSum (k := 26) (d := 10) (H := 7598) rows (by decide) (by decide)
  apply rowSum_sparse (b := 20) (m := 6) (d := 10) (H := 7598) (weight := fun _ => 1) (xs := []) check rows elimOK (by decide) (by decide) cover7598 (by decide) (by decide) (by decide +kernel)
  decide +kernel

theorem cover7599 : P.CoversSplit 26 10 7599 0 :=
  coversSplit check rows (by decide) (by decide) (xs := [923]) (by decide +kernel)

theorem h7599 : P.leaf 36 7599 = 0 := by
  apply leaf_of_rowSum (k := 26) (d := 10) (H := 7599) rows (by decide) (by decide)
  apply rowSum_sparse (b := 20) (m := 6) (d := 10) (H := 7599) (weight := fun _ => 1) (xs := []) check rows elimOK (by decide) (by decide) cover7599 (by decide) (by decide) (by decide +kernel)
  decide +kernel

theorem cover7606 : P.CoversSplit 26 10 7606 0 :=
  coversSplit check rows (by decide) (by decide) (xs := [929]) (by decide +kernel)

theorem h7606 : P.leaf 36 7606 = 0 := by
  apply leaf_of_rowSum (k := 26) (d := 10) (H := 7606) rows (by decide) (by decide)
  apply rowSum_sparse (b := 20) (m := 6) (d := 10) (H := 7606) (weight := fun _ => 1) (xs := []) check rows elimOK (by decide) (by decide) cover7606 (by decide) (by decide) (by decide +kernel)
  decide +kernel

theorem cover7607 : P.CoversSplit 26 10 7607 0 :=
  coversSplit check rows (by decide) (by decide) (xs := [929]) (by decide +kernel)

theorem h7607 : P.leaf 36 7607 = 0 := by
  apply leaf_of_rowSum (k := 26) (d := 10) (H := 7607) rows (by decide) (by decide)
  apply rowSum_sparse (b := 20) (m := 6) (d := 10) (H := 7607) (weight := fun _ => 1) (xs := []) check rows elimOK (by decide) (by decide) cover7607 (by decide) (by decide) (by decide +kernel)
  decide +kernel

theorem cover7610 : P.CoversSplit 26 10 7610 0 :=
  coversSplit check rows (by decide) (by decide) (xs := [923]) (by decide +kernel)

theorem h7610 : P.leaf 36 7610 = 0 := by
  apply leaf_of_rowSum (k := 26) (d := 10) (H := 7610) rows (by decide) (by decide)
  apply rowSum_sparse (b := 20) (m := 6) (d := 10) (H := 7610) (weight := fun _ => 1) (xs := []) check rows elimOK (by decide) (by decide) cover7610 (by decide) (by decide) (by decide +kernel)
  decide +kernel

theorem cover7611 : P.CoversSplit 26 10 7611 0 :=
  coversSplit check rows (by decide) (by decide) (xs := [923]) (by decide +kernel)

theorem h7611 : P.leaf 36 7611 = 0 := by
  apply leaf_of_rowSum (k := 26) (d := 10) (H := 7611) rows (by decide) (by decide)
  apply rowSum_sparse (b := 20) (m := 6) (d := 10) (H := 7611) (weight := fun _ => 1) (xs := []) check rows elimOK (by decide) (by decide) cover7611 (by decide) (by decide) (by decide +kernel)
  decide +kernel

theorem cover7612 : P.CoversSplit 26 10 7612 0 :=
  coversSplit check rows (by decide) (by decide) (xs := [923]) (by decide +kernel)

theorem h7612 : P.leaf 36 7612 = 0 := by
  apply leaf_of_rowSum (k := 26) (d := 10) (H := 7612) rows (by decide) (by decide)
  apply rowSum_sparse (b := 20) (m := 6) (d := 10) (H := 7612) (weight := fun _ => 1) (xs := []) check rows elimOK (by decide) (by decide) cover7612 (by decide) (by decide) (by decide +kernel)
  decide +kernel

theorem cover7613 : P.CoversSplit 26 10 7613 0 :=
  coversSplit check rows (by decide) (by decide) (xs := [923]) (by decide +kernel)

theorem h7613 : P.leaf 36 7613 = 0 := by
  apply leaf_of_rowSum (k := 26) (d := 10) (H := 7613) rows (by decide) (by decide)
  apply rowSum_sparse (b := 20) (m := 6) (d := 10) (H := 7613) (weight := fun _ => 1) (xs := []) check rows elimOK (by decide) (by decide) cover7613 (by decide) (by decide) (by decide +kernel)
  decide +kernel

theorem cover7614 : P.CoversSplit 26 10 7614 0 :=
  coversSplit check rows (by decide) (by decide) (xs := [923]) (by decide +kernel)

theorem h7614 : P.leaf 36 7614 = 0 := by
  apply leaf_of_rowSum (k := 26) (d := 10) (H := 7614) rows (by decide) (by decide)
  apply rowSum_sparse (b := 20) (m := 6) (d := 10) (H := 7614) (weight := fun _ => 1) (xs := []) check rows elimOK (by decide) (by decide) cover7614 (by decide) (by decide) (by decide +kernel)
  decide +kernel

theorem cover7615 : P.CoversSplit 26 10 7615 0 :=
  coversSplit check rows (by decide) (by decide) (xs := [923]) (by decide +kernel)

theorem h7615 : P.leaf 36 7615 = 0 := by
  apply leaf_of_rowSum (k := 26) (d := 10) (H := 7615) rows (by decide) (by decide)
  apply rowSum_sparse (b := 20) (m := 6) (d := 10) (H := 7615) (weight := fun _ => 1) (xs := []) check rows elimOK (by decide) (by decide) cover7615 (by decide) (by decide) (by decide +kernel)
  decide +kernel

theorem cover7660 : P.CoversSplit 26 10 7660 0 :=
  coversSplit check rows (by decide) (by decide) (xs := [923]) (by decide +kernel)

theorem h7660 : P.leaf 36 7660 = 0 := by
  apply leaf_of_rowSum (k := 26) (d := 10) (H := 7660) rows (by decide) (by decide)
  apply rowSum_sparse (b := 20) (m := 6) (d := 10) (H := 7660) (weight := fun _ => 1) (xs := []) check rows elimOK (by decide) (by decide) cover7660 (by decide) (by decide) (by decide +kernel)
  decide +kernel

theorem cover7661 : P.CoversSplit 26 10 7661 0 :=
  coversSplit check rows (by decide) (by decide) (xs := [923]) (by decide +kernel)

theorem h7661 : P.leaf 36 7661 = 0 := by
  apply leaf_of_rowSum (k := 26) (d := 10) (H := 7661) rows (by decide) (by decide)
  apply rowSum_sparse (b := 20) (m := 6) (d := 10) (H := 7661) (weight := fun _ => 1) (xs := []) check rows elimOK (by decide) (by decide) cover7661 (by decide) (by decide) (by decide +kernel)
  decide +kernel

theorem cover7662 : P.CoversSplit 26 10 7662 0 :=
  coversSplit check rows (by decide) (by decide) (xs := [923]) (by decide +kernel)

theorem h7662 : P.leaf 36 7662 = 0 := by
  apply leaf_of_rowSum (k := 26) (d := 10) (H := 7662) rows (by decide) (by decide)
  apply rowSum_sparse (b := 20) (m := 6) (d := 10) (H := 7662) (weight := fun _ => 1) (xs := []) check rows elimOK (by decide) (by decide) cover7662 (by decide) (by decide) (by decide +kernel)
  decide +kernel

theorem cover7663 : P.CoversSplit 26 10 7663 0 :=
  coversSplit check rows (by decide) (by decide) (xs := [923]) (by decide +kernel)

theorem h7663 : P.leaf 36 7663 = 0 := by
  apply leaf_of_rowSum (k := 26) (d := 10) (H := 7663) rows (by decide) (by decide)
  apply rowSum_sparse (b := 20) (m := 6) (d := 10) (H := 7663) (weight := fun _ => 1) (xs := []) check rows elimOK (by decide) (by decide) cover7663 (by decide) (by decide) (by decide +kernel)
  decide +kernel

theorem cover7678 : P.CoversSplit 26 10 7678 0 :=
  coversSplit check rows (by decide) (by decide) (xs := [923]) (by decide +kernel)

theorem h7678 : P.leaf 36 7678 = 0 := by
  apply leaf_of_rowSum (k := 26) (d := 10) (H := 7678) rows (by decide) (by decide)
  apply rowSum_sparse (b := 20) (m := 6) (d := 10) (H := 7678) (weight := fun _ => 1) (xs := []) check rows elimOK (by decide) (by decide) cover7678 (by decide) (by decide) (by decide +kernel)
  decide +kernel

theorem cover7679 : P.CoversSplit 26 10 7679 0 :=
  coversSplit check rows (by decide) (by decide) (xs := [923]) (by decide +kernel)

theorem h7679 : P.leaf 36 7679 = 0 := by
  apply leaf_of_rowSum (k := 26) (d := 10) (H := 7679) rows (by decide) (by decide)
  apply rowSum_sparse (b := 20) (m := 6) (d := 10) (H := 7679) (weight := fun _ => 1) (xs := []) check rows elimOK (by decide) (by decide) cover7679 (by decide) (by decide) (by decide +kernel)
  decide +kernel

theorem cover76104 : P.CoversSplit 26 10 76104 0x8000000000000000000000000000000000000000000000000000000000000000000000000000000000000500000000000000000000000000000000000000000500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 :=
  coversSplit check rows (by decide) (by decide) (xs := [481, 482, 530, 579, 629, 636, 972, 979, 1322, 1665]) (by decide +kernel)

theorem h76104 : P.leaf 36 76104 = 6562 := by
  apply leaf_of_rowSum (k := 26) (d := 10) (H := 76104) rows (by decide) (by decide)
  apply rowSum_sparse (b := 20) (m := 6) (d := 10) (H := 76104) (weight := fun _ => 1) (xs := [512, 514, 680, 682, 1023]) check rows elimOK (by decide) (by decide) cover76104 (by decide) (by decide) (by decide +kernel)
  decide +kernel

theorem h8064 : P.leaf 36 8064 = 6562 :=
  orient325 (v := 76104) (by decide) (by decide +kernel) h76104

theorem cover8065 : P.CoversSplit 26 10 8065 0x800000000000000f000000000000000f000000000000000f0000000000000008000000000000000f000000000000000a000000000000000f0000000000000008000000000000000f000000000000000f000000000000000c0000000000000008000000000000000f000000000000000a000000000000000c0000000000000008 :=
  coversSplit check rows (by decide) (by decide) (xs := [481, 489, 530, 538, 608, 922, 930, 972, 979, 1658, 1665]) (by decide +kernel)

noncomputable def f8065 (i : ℕ) := rowWeight keep0 twice0 i * P.leaf 26 (8258560 + i)

theorem c8065_0 : rowSum f8065 0 1024 = 631525 := by
  apply weightedChunk_eq (b := 20) (m := 6) (d := 10) (H := 8065) (keep := keep0) (twice := twice0) check rows elimOK (by decide) (by decide) cover8065 (by decide)
  decide +kernel

theorem sum8065 : rowSum f8065 0 1024 = 631525 :=
  c8065_0

theorem h8065 : P.leaf 36 8065 = 631525 :=
  leaf_weighted (k := 26) (d := 10) (H := 8065) (keep := keep0) (twice := twice0) rows (by decide) (by decide) (bal0) (invRow0 (H := 8065) (by decide) (by decide +kernel)) sum8065

theorem cover8066 : P.CoversSplit 26 10 8066 0 :=
  coversSplit check rows (by decide) (by decide) (xs := [923]) (by decide +kernel)

theorem h8066 : P.leaf 36 8066 = 0 := by
  apply leaf_of_rowSum (k := 26) (d := 10) (H := 8066) rows (by decide) (by decide)
  apply rowSum_sparse (b := 20) (m := 6) (d := 10) (H := 8066) (weight := fun _ => 1) (xs := []) check rows elimOK (by decide) (by decide) cover8066 (by decide) (by decide) (by decide +kernel)
  decide +kernel

theorem cover8067 : P.CoversSplit 26 10 8067 0 :=
  coversSplit check rows (by decide) (by decide) (xs := [923]) (by decide +kernel)

theorem h8067 : P.leaf 36 8067 = 0 := by
  apply leaf_of_rowSum (k := 26) (d := 10) (H := 8067) rows (by decide) (by decide)
  apply rowSum_sparse (b := 20) (m := 6) (d := 10) (H := 8067) (weight := fun _ => 1) (xs := []) check rows elimOK (by decide) (by decide) cover8067 (by decide) (by decide) (by decide +kernel)
  decide +kernel

theorem cover8070 : P.CoversSplit 26 10 8070 0 :=
  coversSplit check rows (by decide) (by decide) (xs := [923]) (by decide +kernel)

theorem h8070 : P.leaf 36 8070 = 0 := by
  apply leaf_of_rowSum (k := 26) (d := 10) (H := 8070) rows (by decide) (by decide)
  apply rowSum_sparse (b := 20) (m := 6) (d := 10) (H := 8070) (weight := fun _ => 1) (xs := []) check rows elimOK (by decide) (by decide) cover8070 (by decide) (by decide) (by decide +kernel)
  decide +kernel

theorem cover8071 : P.CoversSplit 26 10 8071 0 :=
  coversSplit check rows (by decide) (by decide) (xs := [923]) (by decide +kernel)

theorem h8071 : P.leaf 36 8071 = 0 := by
  apply leaf_of_rowSum (k := 26) (d := 10) (H := 8071) rows (by decide) (by decide)
  apply rowSum_sparse (b := 20) (m := 6) (d := 10) (H := 8071) (weight := fun _ => 1) (xs := []) check rows elimOK (by decide) (by decide) cover8071 (by decide) (by decide) (by decide +kernel)
  decide +kernel

theorem cover76268 : P.CoversSplit 26 10 76268 0x8000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 :=
  coversSplit check rows (by decide) (by decide) (xs := [433, 629, 636, 874, 881, 972, 979, 1315, 1322, 1658, 1665]) (by decide +kernel)

theorem h76268 : P.leaf 36 76268 = 128506 := by
  apply leaf_of_rowSum (k := 26) (d := 10) (H := 76268) rows (by decide) (by decide)
  apply rowSum_sparse (b := 20) (m := 6) (d := 10) (H := 76268) (weight := fun _ => 1) (xs := [768, 1023]) check rows elimOK (by decide) (by decide) cover76268 (by decide) (by decide) (by decide +kernel)
  decide +kernel

theorem h8078 : P.leaf 36 8078 = 128506 :=
  orient325 (v := 76268) (by decide) (by decide +kernel) h76268

theorem cover8079 : P.CoversSplit 26 10 8079 0xffff0000000000080f0f00000000000800ff00000000000800080000000000080f0f0a0a000000080a0a0a0a00000008000f000a00000008000800080000000800ff000000cc0008000f0000000c000800cc000000cc00080008000000080008000f000a000c0008000a000a00080008000c0008000c00080008000800080008 :=
  coversSplit check rows (by decide) (by decide) (xs := [530, 538, 1265, 1273, 1315, 1322, 1658, 1665]) (by decide +kernel)

noncomputable def f8079 (i : ℕ) := rowWeight keep0 twice0 i * P.leaf 26 (8272896 + i)

theorem c8079_0 : rowSum f8079 0 1024 = 6808402 := by
  apply weightedChunk_eq (b := 20) (m := 6) (d := 10) (H := 8079) (keep := keep0) (twice := twice0) check rows elimOK (by decide) (by decide) cover8079 (by decide)
  decide +kernel

theorem sum8079 : rowSum f8079 0 1024 = 6808402 :=
  c8079_0

theorem h8079 : P.leaf 36 8079 = 6808402 :=
  leaf_weighted (k := 26) (d := 10) (H := 8079) (keep := keep0) (twice := twice0) rows (by decide) (by decide) (bal0) (invRow0 (H := 8079) (by decide) (by decide +kernel)) sum8079

theorem cover8082 : P.CoversSplit 26 10 8082 0 :=
  coversSplit check rows (by decide) (by decide) (xs := [923]) (by decide +kernel)

theorem h8082 : P.leaf 36 8082 = 0 := by
  apply leaf_of_rowSum (k := 26) (d := 10) (H := 8082) rows (by decide) (by decide)
  apply rowSum_sparse (b := 20) (m := 6) (d := 10) (H := 8082) (weight := fun _ => 1) (xs := []) check rows elimOK (by decide) (by decide) cover8082 (by decide) (by decide) (by decide +kernel)
  decide +kernel

theorem cover8083 : P.CoversSplit 26 10 8083 0 :=
  coversSplit check rows (by decide) (by decide) (xs := [923]) (by decide +kernel)

theorem h8083 : P.leaf 36 8083 = 0 := by
  apply leaf_of_rowSum (k := 26) (d := 10) (H := 8083) rows (by decide) (by decide)
  apply rowSum_sparse (b := 20) (m := 6) (d := 10) (H := 8083) (weight := fun _ => 1) (xs := []) check rows elimOK (by decide) (by decide) cover8083 (by decide) (by decide) (by decide +kernel)
  decide +kernel

theorem cover8084 : P.CoversSplit 26 10 8084 0 :=
  coversSplit check rows (by decide) (by decide) (xs := [929]) (by decide +kernel)

theorem h8084 : P.leaf 36 8084 = 0 := by
  apply leaf_of_rowSum (k := 26) (d := 10) (H := 8084) rows (by decide) (by decide)
  apply rowSum_sparse (b := 20) (m := 6) (d := 10) (H := 8084) (weight := fun _ => 1) (xs := []) check rows elimOK (by decide) (by decide) cover8084 (by decide) (by decide) (by decide +kernel)
  decide +kernel

theorem cover8085 : P.CoversSplit 26 10 8085 0 :=
  coversSplit check rows (by decide) (by decide) (xs := [929]) (by decide +kernel)

theorem h8085 : P.leaf 36 8085 = 0 := by
  apply leaf_of_rowSum (k := 26) (d := 10) (H := 8085) rows (by decide) (by decide)
  apply rowSum_sparse (b := 20) (m := 6) (d := 10) (H := 8085) (weight := fun _ => 1) (xs := []) check rows elimOK (by decide) (by decide) cover8085 (by decide) (by decide) (by decide +kernel)
  decide +kernel

theorem cover8086 : P.CoversSplit 26 10 8086 0 :=
  coversSplit check rows (by decide) (by decide) (xs := [923]) (by decide +kernel)

theorem h8086 : P.leaf 36 8086 = 0 := by
  apply leaf_of_rowSum (k := 26) (d := 10) (H := 8086) rows (by decide) (by decide)
  apply rowSum_sparse (b := 20) (m := 6) (d := 10) (H := 8086) (weight := fun _ => 1) (xs := []) check rows elimOK (by decide) (by decide) cover8086 (by decide) (by decide) (by decide +kernel)
  decide +kernel

theorem cover8087 : P.CoversSplit 26 10 8087 0 :=
  coversSplit check rows (by decide) (by decide) (xs := [923]) (by decide +kernel)

theorem h8087 : P.leaf 36 8087 = 0 := by
  apply leaf_of_rowSum (k := 26) (d := 10) (H := 8087) rows (by decide) (by decide)
  apply rowSum_sparse (b := 20) (m := 6) (d := 10) (H := 8087) (weight := fun _ => 1) (xs := []) check rows elimOK (by decide) (by decide) cover8087 (by decide) (by decide) (by decide +kernel)
  decide +kernel

theorem cover8092 : P.CoversSplit 26 10 8092 0 :=
  coversSplit check rows (by decide) (by decide) (xs := [923]) (by decide +kernel)

theorem h8092 : P.leaf 36 8092 = 0 := by
  apply leaf_of_rowSum (k := 26) (d := 10) (H := 8092) rows (by decide) (by decide)
  apply rowSum_sparse (b := 20) (m := 6) (d := 10) (H := 8092) (weight := fun _ => 1) (xs := []) check rows elimOK (by decide) (by decide) cover8092 (by decide) (by decide) (by decide +kernel)
  decide +kernel

def seg : List (ℕ × ℕ) := [(7597, 720), (7598, 720), (7599, 720), (7606, 360), (7607, 360), (7610, 360), (7611, 360), (7612, 720), (7613, 720), (7614, 720), (7615, 720), (7660, 180), (7661, 180), (7662, 360), (7663, 360), (7678, 180), (7679, 180), (8064, 60), (8065, 60), (8066, 360), (8067, 360), (8070, 360), (8071, 360), (8078, 120), (8079, 120), (8082, 180), (8083, 180), (8084, 360), (8085, 360), (8086, 720), (8087, 720), (8092, 360)]

theorem segOK : checkSeg 20 perms 7597 8093 seg = true :=
  checkSeg_of_cols colsOK (by decide +kernel)

theorem total : OrbitSeg 20 perms (P.leaf 36) 7597 8093 12600 870714180 :=
  OrbitSeg.of_checkSum segOK (by decide +kernel) (W' := 870714180)
    (SegSum.cons (w := 720) h7597 (SegSum.cons (w := 720) h7598 (SegSum.cons (w := 720) h7599 (SegSum.cons (w := 360) h7606 (SegSum.cons (w := 360) h7607 (SegSum.cons (w := 360) h7610 (SegSum.cons (w := 360) h7611 (SegSum.cons (w := 720) h7612 (SegSum.cons (w := 720) h7613 (SegSum.cons (w := 720) h7614 (SegSum.cons (w := 720) h7615 (SegSum.cons (w := 180) h7660 (SegSum.cons (w := 180) h7661 (SegSum.cons (w := 360) h7662 (SegSum.cons (w := 360) h7663 (SegSum.cons (w := 180) h7678 (SegSum.cons (w := 180) h7679 (SegSum.cons (w := 60) h8064 (SegSum.cons (w := 60) h8065 (SegSum.cons (w := 360) h8066 (SegSum.cons (w := 360) h8067 (SegSum.cons (w := 360) h8070 (SegSum.cons (w := 360) h8071 (SegSum.cons (w := 120) h8078 (SegSum.cons (w := 120) h8079 (SegSum.cons (w := 180) h8082 (SegSum.cons (w := 180) h8083 (SegSum.cons (w := 360) h8084 (SegSum.cons (w := 360) h8085 (SegSum.cons (w := 720) h8086 (SegSum.cons (w := 720) h8087 (SegSum.cons (w := 360) h8092 (show SegSum (P.leaf 36) [] 0 from rfl))))))))))))))))))))))))))))))))) (by decide)

end RACert.S6N0.C0.S14
