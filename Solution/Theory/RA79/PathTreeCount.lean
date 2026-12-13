/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Solution.Theory.RA79.PathTreeShape
public import Solution.Theory.RA79.CrossMatching

/-!
# Counting components of the reduced graph

A single edge contributes one terminal pair. Every other component
contributes both end edges of a longest path. The length restrictions
ensure there are no cross edges between the selected pairs.
-/

@[expose] public section
namespace RACatalog.S0N2.RA79.PairSamples.CrossingGraph
open Deletion SimpleGraph
variable {X : Type*} {M : code.Rep X} {b n : ℕ} {p : ℕ → Node M b}

abbrev Part (M : code.Rep X) (b : ℕ) := (graph M b).ConnectedComponent

def Single (c : Part M b) :=
  ∃ x y : Node M b, (graph M b).connectedComponentMk x = c ∧
    (graph M b).Adj x y ∧ IsLeaf x ∧ IsLeaf y

theorem component_path (k : Blue b) (c : Part M b) :
    ∃ n p, Longest p n ∧ (graph M b).connectedComponentMk (p 0) = c := by
  induction c using ConnectedComponent.ind with
  | h x =>
    obtain ⟨n,p,t,r⟩ := longest_exists k x
    exact ⟨n,p,t,ConnectedComponent.sound r.symm⟩

theorem Longest.large (a : Longest p n) (k : Blue b) (no : ¬ HasSix M b)
    (h : ¬ Single ((graph M b).connectedComponentMk (p 0))) : 4 ≤ n := by
  rcases a.lengths k no with rfl|u
  · exact (h ⟨p 0,p 1,rfl,a.edge 0 (by decide),a.startLeaf k no,(a.endTip k no).2.1⟩).elim
  exact u

theorem Longest.single_iff (a : Longest p n) (k : Blue b) (no : ¬ HasSix M b) :
    Single ((graph M b).connectedComponentMk (p 0)) ↔ n = 1 := by
  constructor
  · rintro ⟨x,y,e,xy,u,v⟩
    have reach := ConnectedComponent.eq.mp e
    have only {w} (h : (graph M b).Reachable x w) : w = x ∨ w = y := by
      obtain ⟨s⟩ := h.symm
      suffices ∀ z q, (graph M b).Walk z q → (q = x ∨ q = y) → z = x ∨ z = y from
        this _ _ s (.inl rfl)
      intro z q path
      induction path with
      | nil => exact id
      | cons edge _ ih =>
        intro f
        rcases ih f with rfl|rfl
        · exact .inr (u _ _ edge.symm xy)
        exact .inl (v _ _ edge.symm xy.symm)
    rcases a.lengths k no with t|t
    · exact t
    have middle : IsLeaf (p 1) := by
      rcases only (reach.trans (a.reach (show 1 ≤ n by omega))) with r|r
      · exact r.symm ▸ u
      exact r.symm ▸ v
    exact (a.inner (by decide) (by omega) middle).elim
  rintro rfl
  exact ⟨p 0,p 1,rfl,a.edge 0 (by decide),a.startLeaf k no,(a.endTip k no).2.1⟩

private theorem tipEnds {x y : Node M b} (a : Tip x y) :
    ∃ i : Vertex M b, ∃ j : Vertex M (7 - b), (Terminal i j ∨ Terminal j i) ∧
      (Sum.inl i = x ∨ Sum.inl i = y) ∧ (Sum.inr j = x ∨ Sum.inr j = y) := by
  cases x <;> cases y
  · exact False.elim a.1
  · exact ⟨_,_,.inl (tipLeft a),.inl rfl,.inr rfl⟩
  · exact ⟨_,_,.inr (tipRight a),.inr rfl,.inl rfl⟩
  exact False.elim a.1

theorem tips_bound [Nonempty X] {I : Type*} [Finite I] (k : Blue b)
    (x y : I → Node M b) (a : ∀ i, Tip (x i) (y i))
    (apart : ∀ i j, i ≠ j → ∀ u v, (u = x i ∨ u = y i) → (v = x j ∨ v = y j) →
      ¬ (graph M b).Adj u v) : Nat.card I ≤ 6 := by
  let := Fintype.ofFinite I
  choose A B t left right using fun i ↦ tipEnds (a i)
  rw [Nat.card_eq_fintype_card]
  exact terminal_matching k A B t fun i j e ↦
    apart i j e (.inl (A i)) (.inr (B j)) (left i) (right j)

private abbrev Picks (M : code.Rep X) (b : ℕ) :=
  {c : Part M b // Single c} ⊕ ({c : Part M b // ¬ Single c} × Bool)

private def partOf (i : Picks M b) : Part M b := i.elim Subtype.val fun u ↦ u.1.val

private def lastEnd (i : Picks M b) : Bool := i.elim (fun _ ↦ false) Prod.snd

private theorem twoPicks {i j : Picks M b} (diff : i ≠ j) (eq : partOf i = partOf j) :
    ¬ Single (partOf i) ∧ lastEnd i ≠ lastEnd j := by
  rcases i with ⟨c,h⟩|⟨⟨c,h⟩,u⟩ <;> rcases j with ⟨d,g⟩|⟨⟨d,g⟩,v⟩ <;>
    change c = d at eq <;> subst d
  · exact (diff rfl).elim
  · exact (g h).elim
  · exact (h g).elim
  exact ⟨h,fun e ↦ diff (by change u = v at e; subst v; rfl)⟩

theorem component_count [Nonempty X] (k : Blue b) (no : ¬ HasSix M b) :
    Nat.card {c : Part M b // Single c} + 2 * Nat.card {c : Part M b // ¬ Single c} ≤ 6 := by
  classical
  have := node_finite M k
  choose n p path part using component_path (M := M) k
  let u (i : Picks M b) := if lastEnd i then n (partOf i) else 0
  let v (i : Picks M b) := if lastEnd i then n (partOf i) - 1 else 1
  let x (i : Picks M b) := p (partOf i) (u i)
  let y (i : Picks M b) := p (partOf i) (v i)
  have tip (i) : Tip (x i) (y i) := by
    unfold x y u v
    split
    · exact (path _).endTip k no
    exact (path _).startTip k no
  have pos (i : Picks M b) (z : Node M b) (e : z = x i ∨ z = y i) :
      ∃ j ≤ n (partOf i), z = p (partOf i) j ∧
        (if lastEnd i then n (partOf i) ≤ j + 1 else j ≤ 1) := by
    have t := (path (partOf i)).positive k
    rcases e with rfl|rfl
    · refine ⟨u i,?_,rfl,?_⟩ <;> unfold u <;> split_ifs <;> omega
    refine ⟨v i,?_,rfl,?_⟩ <;> unfold v <;> split_ifs <;> omega
  have bound : Nat.card (Picks M b) ≤ 6 := by
    apply tips_bound k x y tip
    intro i j diff s t es et edge
    obtain ⟨m,hm,rfl,left⟩ := pos i s es
    obtain ⟨r,hr,rfl,right⟩ := pos j t et
    have eq : partOf i = partOf j :=
      (part _).symm.trans ((ConnectedComponent.sound
        (((path _).reach hm).trans (edge.reachable.trans ((path _).reach hr).symm))).trans (part _))
    obtain ⟨big,ne⟩ := twoPicks diff eq
    rw [← eq] at hr right edge
    have lim := (path (partOf i)).large k no (by rwa [part])
    have := (path _).adjacent k no hm hr edge
    split_ifs at left right <;> first | omega | simp_all
  have cb : Nat.card Bool = 2 := by rw [Nat.card_eq_fintype_card]; decide
  simpa only [Picks,Nat.card_sum,Nat.card_prod,cb,mul_comm] using bound

end RACatalog.S0N2.RA79.PairSamples.CrossingGraph
