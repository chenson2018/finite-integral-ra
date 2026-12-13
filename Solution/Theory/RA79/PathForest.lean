/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Solution.Theory.RA79.PathOrientation
public import Solution.Theory.RA79.CrossSquare
public import Mathlib.Combinatorics.SimpleGraph.Acyclic

/-!
# Shortening cycles in the reduced graph

Use the disjoint sum of the two parts for the ordinary undirected
graph. A chord between positions i and j of a simple cycle gives
a shorter cycle by retaining the segment from i through j.
-/

@[expose] public section
namespace RACatalog.S0N2.RA79.PairSamples.CrossingGraph
open Deletion
variable {X : Type*} {M : code.Rep X} {b n : ℕ}

/-- The undirected form of the reduced crossing graph. -/
def graph (M : code.Rep X) (b : ℕ) : SimpleGraph (Vertex M b ⊕ Vertex M (7 - b)) where
  Adj
    | .inl i, .inr j => adj i j
    | .inr j, .inl i => adj i j
    | _, _ => False
  symm := ⟨by intro i j; cases i <;> cases j <;> exact id⟩
  loopless := ⟨by intro i; cases i <;> exact id⟩

/-- An alternating cycle. Distinctness is required within each part.
There may be further edges between the listed vertices. -/
structure Alternating (f : Fin n → Vertex M b) (g : Fin n → Vertex M (7 - b)) : Prop where
  size : 2 ≤ n
  left : Function.Injective f
  right : Function.Injective g
  edge : ∀ i j, i = j ∨ cycleStep n j.val i.val → adj (f i) (g j)

theorem hasSix_iff : HasSix M b ↔
    ∃ f : Fin 3 → Vertex M b, ∃ g : Fin 3 → Vertex M (7 - b), Chordless f g := by
  constructor
  · rintro ⟨f,g,h⟩
    refine ⟨f,fun j ↦ g ⟨(j.val + 2) % 3, by omega⟩,fun i j ↦ ?_⟩
    rw [h,Ne,Fin.ext_iff,Fin.ext_iff]
    unfold cycleStep
    dsimp
    omega
  rintro ⟨f,g,h⟩
  refine ⟨f,fun j ↦ g ⟨(j.val + 1) % 3, by omega⟩,fun i j ↦ ?_⟩
  rw [h,Ne,Fin.ext_iff,Fin.ext_iff]
  unfold cycleStep
  dsimp
  omega

section Shortening
variable {Y : Type*} {G : SimpleGraph Y} {p : ℕ → Y}

/-- A list of distinct vertices with consecutive edges and a closing edge. -/
structure Ring (G : SimpleGraph Y) (p : ℕ → Y) (n : ℕ) : Prop where
  size : 3 ≤ n
  distinct : Set.InjOn p (Set.Iio n)
  edge : ∀ i, i + 1 < n → G.Adj (p i) (p (i + 1))
  close : G.Adj (p (n - 1)) (p 0)

def NoChord (G : SimpleGraph Y) (p : ℕ → Y) (n : ℕ) :=
  ∀ i j, i < n → j < n → (G.Adj (p i) (p j) ↔ cycleStep n i j ∨ cycleStep n j i)

theorem Ring.shorter (a : Ring G p n) {i j : ℕ} (gap : i + 1 < j)
    (small : j < n) (e : G.Adj (p i) (p j)) : Ring G (fun t ↦ p (i + t)) (j - i + 1) := by
  refine ⟨by omega,?_,?_,?_⟩
  · intro t ht u hu eq
    change t < _ at ht
    change u < _ at hu
    exact Nat.add_left_cancel (a.distinct (x₁ := i + t) (x₂ := i + u)
      (show i + t < n by omega) (show i + u < n by omega) eq)
  · intro t ht
    exact a.edge (i + t) (by omega)
  · rw [show i + (j - i + 1 - 1) = j by omega,Nat.add_zero]
    exact e.symm

theorem Ring.step (a : Ring G p n) {i j : ℕ} (small : j < n) (s : cycleStep n i j) :
    G.Adj (p i) (p j) := by
  rcases s with e|⟨e,rfl⟩
  · subst j
    exact a.edge i small
  rw [show i = n - 1 by omega]
  exact a.close

theorem Ring.reduce (a : Ring G p n) :
    ∃ m q, m ≤ n ∧ Ring G q m ∧ NoChord G q m := by
  induction n using Nat.strong_induction_on generalizing p with
  | ind n ih =>
    by_cases small : ∃ i j, i + 1 < j ∧ j < n ∧ j - i + 1 < n ∧ G.Adj (p i) (p j)
    · obtain ⟨i,j,gap,bound,lt,e⟩ := small
      obtain ⟨m,q,u,r,t⟩ := ih _ lt (a.shorter gap bound e)
      exact ⟨m,q,u.trans lt.le,r,t⟩
    refine ⟨n,p,le_rfl,a,fun i j hi hj ↦ ⟨fun e ↦ ?_,?_⟩⟩
    · have ne : i ≠ j := fun ij ↦ e.ne (congrArg p ij)
      by_contra miss
      unfold cycleStep at miss
      rcases lt_or_gt_of_ne ne with h|h
      · exact small ⟨i,j,by omega,hj,by omega,e⟩
      exact small ⟨j,i,by omega,hi,by omega,e.symm⟩
    rintro (s|s)
    · exact a.step hj s
    exact (a.step hi s).symm

theorem ring_of_cycle {x : Y} {c : G.Walk x x} (a : c.IsCycle) :
    Ring G c.getVert c.length := by
  have h := a.three_le_length
  refine ⟨h,a.getVert_injOn',fun i t ↦ c.adj_getVert_succ (by omega),?_⟩
  have e := c.adj_getVert_succ (i := c.length - 1) (by omega)
  rw [c.getVert_zero]
  rwa [show c.length - 1 + 1 = c.length by omega,c.getVert_length] at e

end Shortening

variable {p : ℕ → Vertex M b ⊕ Vertex M (7 - b)}

private theorem evenPart (a : Ring (graph M b) p n) (start : ∃ i, p 0 = Sum.inl i)
    (m : ℕ) (small : 2 * m < n) : ∃ i, p (2 * m) = Sum.inl i := by
  induction m with
  | zero => exact start
  | succ m ih =>
    obtain ⟨i,e⟩ := ih (by omega)
    have u := a.edge (2 * m) (by omega)
    have v := a.edge (2 * m + 1) (by omega)
    rw [e] at u
    rw [show 2 * (m + 1) = 2 * m + 1 + 1 by omega]
    cases h : p (2 * m + 1) with
    | inl j => rw [h] at u; exact False.elim u
    | inr j =>
      rw [h] at v
      cases h' : p (2 * m + 1 + 1) with
      | inl t => exact ⟨t,rfl⟩
      | inr t => rw [h'] at v; exact False.elim v

private theorem oddPart (a : Ring (graph M b) p n) (start : ∃ i, p 0 = Sum.inl i)
    (m : ℕ) (small : 2 * m + 1 < n) : ∃ i, p (2 * m + 1) = Sum.inr i := by
  obtain ⟨i,h⟩ := evenPart a start m (by omega)
  have u := a.edge (2 * m) small
  rw [h] at u
  cases e : p (2 * m + 1) with
  | inl j => rw [e] at u; exact False.elim u
  | inr j => exact ⟨j,rfl⟩

private theorem splitCycle (a : Ring (graph M b) p n) (c : NoChord (graph M b) p n)
    (start : ∃ i, p 0 = Sum.inl i) :
    ∃ f : Fin (n / 2) → Vertex M b, ∃ g : Fin (n / 2) → Vertex M (7 - b),
      Alternating f g ∧ Chordless f g := by
  have size := a.size
  have even : n % 2 = 0 := by
    by_contra h
    obtain ⟨i,e⟩ := evenPart a start (n / 2) (by omega)
    obtain ⟨j,f⟩ := start
    have t := a.close
    rw [show n - 1 = 2 * (n / 2) by omega,e,f] at t
    exact t
  choose f hf using fun i : Fin (n / 2) ↦ evenPart a start i.val (by omega)
  choose g hg using fun i : Fin (n / 2) ↦ oddPart a start i.val (by omega)
  have ind : Chordless f g := by
    intro i j
    have e := c (2 * i.val) (2 * j.val + 1) (by omega) (by omega)
    rw [hf,hg] at e
    refine e.trans ?_
    rw [Fin.ext_iff]
    unfold cycleStep
    omega
  refine ⟨f,g,⟨by omega,?_,?_,fun i j ↦ (ind i j).mpr⟩,ind⟩
  · intro i j eq
    have e := a.distinct (x₁ := 2 * i.val) (x₂ := 2 * j.val)
      (show 2 * i.val < n by omega) (show 2 * j.val < n by omega) (by rw [hf,hf,eq])
    omega
  intro i j eq
  have e := a.distinct (x₁ := 2 * i.val + 1) (x₂ := 2 * j.val + 1)
    (show 2 * i.val + 1 < n by omega) (show 2 * j.val + 1 < n by omega) (by rw [hg,hg,eq])
  omega

theorem Ring.chordless (a : Ring (graph M b) p n) (c : NoChord (graph M b) p n) :
    ∃ f : Fin (n / 2) → Vertex M b, ∃ g : Fin (n / 2) → Vertex M (7 - b),
      Alternating f g ∧ Chordless f g := by
  cases h : p 0 with
  | inl i => exact splitCycle a c ⟨i,h⟩
  | inr j =>
    have size := a.size
    let q (i : ℕ) := p (n - 1 - i)
    have d : NoChord (graph M b) q n := by
      intro i u hi hu
      refine (c (n - 1 - i) (n - 1 - u) (by omega) (by omega)).trans ?_
      unfold cycleStep
      omega
    have r : Ring (graph M b) q n := by
      refine ⟨size,?_,?_,?_⟩
      · intro i hi u hu e
        change i < n at hi
        change u < n at hu
        have := a.distinct (x₁ := n - 1 - i) (x₂ := n - 1 - u)
          (show n - 1 - i < n by omega) (show n - 1 - u < n by omega) e
        omega
      · exact fun i t ↦ (d i (i + 1) (by omega) t).mpr (.inl (.inl rfl))
      exact (d (n - 1) 0 (by omega) (by omega)).mpr (.inl (.inr ⟨by omega,rfl⟩))
    apply splitCycle r d
    have e := a.close
    rw [h] at e
    change ∃ i, p (n - 1) = Sum.inl i
    cases t : p (n - 1) with
    | inl i => exact ⟨i,rfl⟩
    | inr i => rw [t] at e; exact False.elim e

theorem Alternating.ring {f : Fin n → Vertex M b} {g : Fin n → Vertex M (7 - b)}
    (a : Alternating f g) : ∃ p, Ring (graph M b) p (2 * n) := by
  have size := a.size
  let h (i : ℕ) : Fin n := ⟨if i / 2 < n then i / 2 else 0,by split <;> omega⟩
  have hh (i : ℕ) (t : i < 2 * n) : (h i).val = i / 2 :=
    ite_eq_left (show i / 2 < n by omega)
  let v (i : ℕ) : Vertex M b ⊕ Vertex M (7 - b) :=
    if i % 2 = 0 then Sum.inl (f (h i)) else Sum.inr (g (h i))
  refine ⟨v,by omega,?_,?_,?_⟩
  · intro i hi j hj eq
    change i < 2 * n at hi
    change j < 2 * n at hj
    have u := hh i hi
    have w := hh j hj
    unfold v at eq
    split_ifs at eq
    · have := congrArg Fin.val (a.left (Sum.inl.inj eq))
      omega
    have := congrArg Fin.val (a.right (Sum.inr.inj eq))
    omega
  · intro i hi
    have u := hh i (by omega)
    have w := hh (i + 1) hi
    unfold v
    split_ifs
    · omega
    · exact a.edge (h i) (h (i + 1)) (.inl (Fin.ext (by omega)))
    · exact a.edge (h (i + 1)) (h i) (.inr (.inl (by omega)))
    omega
  have u := hh (2 * n - 1) (by omega)
  have w := hh 0 (by omega)
  unfold v
  rw [ite_eq_right (show (2 * n - 1) % 2 ≠ 0 by omega),ite_eq_left (show 0 % 2 = 0 by decide)]
  exact a.edge (h 0) (h (2 * n - 1)) (.inr (.inr ⟨by omega,by omega⟩))

theorem Alternating.notSmall (k : Blue b) (no : ¬ HasSix M b)
    {f : Fin n → Vertex M b} {g : Fin n → Vertex M (7 - b)}
    (a : Alternating f g) (c : Chordless f g) : 4 ≤ n := by
  have sz := a.size
  by_contra u
  have : n = 2 ∨ n = 3 := by omega
  rcases this with rfl|rfl
  · have v : ∀ i j : Fin 2, i = j ∨ cycleStep 2 j.val i.val := by
      intro i j
      rw [Fin.ext_iff]
      unfold cycleStep
      omega
    exact no_square k no (a.edge 0 0 (v _ _)) (a.edge 0 1 (v _ _)) (a.edge 1 0 (v _ _))
      (a.edge 1 1 (v _ _)) (fun e ↦ (by decide : (0 : Fin 2) ≠ 1) (a.left e))
      (fun e ↦ (by decide : (0 : Fin 2) ≠ 1) (a.right e))
  exact no (hasSix_iff.mpr ⟨f,g,c⟩)

end RACatalog.S0N2.RA79.PairSamples.CrossingGraph
