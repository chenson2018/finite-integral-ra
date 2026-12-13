/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Solution.Theory.RA79.UnsignedFourCases
public import Solution.Theory.RA79.UnsignedFourConflict

/-! # Every array in the exhaustive list has a checked obstruction -/

@[expose] public section
namespace RACatalog.S0N2.RA79.UnsignedEnd.Four.Cases

private def Rejected (l : List Array4) := ∀ g ∈ l, ¬ Feasible g

private theorem cons {g : Array4} {l : List Array4}
    (h : ¬ Feasible g) (t : Rejected l) : Rejected (g :: l) := by
  intro a ha
  rcases List.mem_cons.mp ha with rfl|m
  · exact h
  exact t a m

private theorem nil : Rejected [] := by simp [Rejected]

private def same : List Array4 → List Array4 → Bool
  | [],[] => true
  | x::xs,y::ys => decide (∀ i, x i = y i) && same xs ys
  | _,_ => false

private theorem transfer {xs ys : List Array4} (h : Rejected xs)
    (e : same xs ys = true) : Rejected ys := by
  suffices xs = ys by rwa [← this]
  clear h
  induction xs generalizing ys with
  | nil => cases ys <;> first | rfl | contradiction
  | cons x xs ih =>
    cases ys with
    | nil => contradiction
    | cons y ys =>
      rw [same,Bool.and_eq_true,decide_eq_true_eq] at e
      exact congr (congrArg List.cons (funext e.1)) (ih e.2)

set_option maxHeartbeats 4000000 in
-- The kernel reduces the enumeration before matching the explicit list.
private theorem class0 : Rejected (arrays ![(1,2),(0,3),(3,1),(2,0)]) := by
  apply transfer (cons rejected0 (cons rejected1 (cons rejected2 (cons rejected3 (
    cons rejected4 (cons rejected5 (cons rejected6 (cons rejected7 (
    cons rejected8 (cons rejected9 (cons rejected10 (cons rejected11 (
    cons rejected12 (cons rejected13 (cons rejected14 (cons rejected15 (
    cons rejected16 (cons rejected17 (cons rejected18 (cons rejected19 (
    cons rejected20 (cons rejected21 (cons rejected22 (cons rejected23 (
    cons rejected24 (cons rejected25 (cons rejected26 (cons rejected27 (
    cons rejected28 (cons rejected29 (cons rejected30 (cons rejected31 (
    cons rejected32 (cons rejected33 (cons rejected34 (cons rejected35 (
    cons rejected36 (cons rejected37 (cons rejected38 (cons rejected39 (
    cons rejected40 (cons rejected41 (
    cons rejected42 nil)))))))))))))))))))))))))))))))))))))))))))
  decide +kernel

set_option maxHeartbeats 4000000 in
-- The kernel reduces the enumeration before matching the explicit list.
private theorem class1 : Rejected (arrays ![(1,1),(2,3),(3,0),(0,2)]) := by
  apply transfer (cons rejected43 (cons rejected44 (cons rejected45 (cons rejected46 (
    cons rejected47 (cons rejected48 (cons rejected49 (cons rejected50 (
    cons rejected51 (cons rejected52 (cons rejected53 (cons rejected54 (
    cons rejected55 (cons rejected56 (cons rejected57 (cons rejected58 (
    cons rejected59 (cons rejected60 (cons rejected61 (cons rejected62 (
    cons rejected63 (cons rejected64 (cons rejected65 (cons rejected66 (
    cons rejected67 (cons rejected68 (cons rejected69 (cons rejected70 (
    cons rejected71 (cons rejected72 (cons rejected73 (cons rejected74 (
    cons rejected75 (cons rejected76 (cons rejected77 (cons rejected78 (
    cons rejected79 (cons rejected80 (cons rejected81 (cons rejected82 (
    cons rejected83 (cons rejected84 (cons rejected85 (cons rejected86 (
    cons rejected87 (cons rejected88 (cons rejected89 (cons rejected90 (
    cons rejected91 (cons rejected92 (cons rejected93 (cons rejected94 (
    cons rejected95 (cons rejected96 (cons rejected97 (cons rejected98 (
    cons rejected99 (cons rejected100 (cons rejected101 (cons rejected102 (
    cons rejected103 (cons rejected104 (cons rejected105 (cons rejected106 (
    cons rejected107 nil)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  decide +kernel

set_option maxHeartbeats 4000000 in
-- The kernel reduces the enumeration before matching the explicit list.
private theorem class2 : Rejected (arrays ![(1,2),(2,3),(3,0),(0,1)]) := by
  apply transfer (cons rejected108 (cons rejected109 (cons rejected110 (cons rejected111 (
    cons rejected112 (cons rejected113 (cons rejected114 (cons rejected115 (
    cons rejected116 (cons rejected117 (cons rejected118 (cons rejected119 (
    cons rejected120 (cons rejected121 (cons rejected122 (cons rejected123 (
    cons rejected124 (cons rejected125 (cons rejected126 (cons rejected127 (
    cons rejected128 (cons rejected129 (cons rejected130 (cons rejected131 (
    cons rejected132 (cons rejected133 (cons rejected134 (cons rejected135 (
    cons rejected136 (cons rejected137 (cons rejected138 (cons rejected139 (
    cons rejected140 (cons rejected141 (cons rejected142 (cons rejected143 (
    cons rejected144 (cons rejected145 (cons rejected146 (cons rejected147 (
    cons rejected148 (cons rejected149 (
    cons rejected150 nil)))))))))))))))))))))))))))))))))))))))))))
  decide +kernel

theorem reject (H : Block) (h : Canonical H) : ∀ g ∈ arrays H, ¬ Feasible g := by
  rcases h with rfl|rfl|rfl
  · exact class0
  · exact class1
  exact class2

end RACatalog.S0N2.RA79.UnsignedEnd.Four.Cases
