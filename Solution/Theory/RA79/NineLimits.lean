/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import Solution.Theory.RA79.Separator
public import Solution.Theory.Bounded

/-!
# A finite obstruction on nine limits for 79₈₃

In each of three groups of variables, the order is high, low, middle.
An entry m i j describes the label from an earlier realization of i to
a later realization of j. It need not be the converse of m j i.

The checker below uses the kernel unit propagation lemmas of
`Solution.Theory.Bounded`. The certificate uses only the two blue edges
of each return and does not need the sign between its extremes.
-/

@[expose] public section

namespace RACatalog.S0N2.RA79.Nine

open Cslib.RelationAlgebra Cslib.RelationAlgebra.Bounded

abbrev I := Fin 9
abbrev G := Fin 3
abbrev Label := Fin 5

def high (t : G) : I := ⟨3*t.val, by omega⟩
def low (t : G) : I := ⟨3*t.val+1, by omega⟩
def mid (t : G) : I := ⟨3*t.val+2, by omega⟩

/-- The two actual blue edges within group t. -/
def start (t : G) (b : Bool) := if b then mid t else high t
def stop (t : G) (b : Bool) := if b then low t else mid t

structure Matrix where
  m : I → I → ℕ
  range : ∀ i j, 0 < m i j ∧ m i j < 5
  upper : ∀ i t, m i (high t) ≠ 4
  lower : ∀ i t, m i (low t) ≠ 3
  tri : ∀ i j k, code.cyc (m i j) (m j k) (m i k) = true
  early : ∀ t b i, code.cyc 3 (m (stop t b) i) (m (start t b) i) = true
  late : ∀ t b i, code.cyc (m i (start t b)) 3 (m i (stop t b)) = true
  first : m 3 2 = 4
  second : m 6 5 = 4

namespace Proof

-- Each rule generates its own input clause. The last constructor stores
-- the packed learned clause and the backwards distances of its hints.
inductive Line where
  | cover (i j : I)
  | unique (i j : I) (a b : Label)
  | single (i j : I) (a b : Label)
  | tri (i j k : I) (a b c : Label)
  | upper (i : I) (t : G)
  | lower (i : I) (t : G)
  | early (t : G) (d : Bool) (i : I) (a b : Label)
  | late (t : G) (d : Bool) (i : I) (a b : Label)
  | first
  | second
  | learn (clause hints : ℕ)

def idx (i j : I) (a : Label) := 5 * (9 * i.val + j.val) + a.val
def pos (i j : I) (a : Label) : Clause := ⟨1 <<< idx i j a,0⟩
def neg (i j : I) (a : Label) : Clause := ⟨0,1 <<< idx i j a⟩
def join (p q : Clause) : Clause := ⟨p.pos ||| q.pos,p.neg ||| q.neg⟩

def Line.cl : Line → Clause
  | .cover i j => join (join (pos i j 1) (pos i j 2)) (join (pos i j 3) (pos i j 4))
  | .unique i j a b => join (neg i j a) (neg i j b)
  | .single i j a b => join (neg i j a) (neg j i b)
  | .tri i j k a b c => join (neg i j a) (join (neg j k b) (neg i k c))
  | .upper i t => neg i (high t) 4
  | .lower i t => neg i (low t) 3
  | .early t d i a b => join (neg (stop t d) i a) (neg (start t d) i b)
  | .late t d i a b => join (neg i (start t d) a) (neg i (stop t d) b)
  | .first => pos 3 2 4
  | .second => pos 6 5 4
  | .learn z _ => clauseOf 10 z

def check (db : Bank Line) (i : ℕ) : Bool :=
  match db.read i with
  | .unique _ _ a b => a != b
  | .single _ _ a b => decide ((a.val = 1 ∨ a.val = 2) ∧ (b.val = 1 ∨ b.val = 2))
  | .tri _ _ _ a b c => !code.cyc a b c
  | .early _ _ _ a b => !code.cyc 3 a b
  | .late _ _ _ a b => !code.cyc a 3 b
  | .learn _ hints => learnedOk (fun j ↦ (db.read j).cl) i 11 hints
  | _ => true

private def value (p : Matrix) (n : ℕ) :=
  ∃ i j a, idx i j a = n ∧ p.m i j = a.val

private theorem joinOk {v : ℕ → Prop} {a b} (h : Valid v a ∨ Valid v b) :
    Valid v (join a b) := by
  simp only [Valid,join,Nat.testBit_or,Bool.or_eq_true] at *
  rcases h with ((⟨i,x,y⟩ | ⟨i,x,y⟩) | (⟨i,x,y⟩ | ⟨i,x,y⟩))
  · exact .inl ⟨i,.inl x,y⟩
  · exact .inr ⟨i,.inl x,y⟩
  · exact .inl ⟨i,.inr x,y⟩
  · exact .inr ⟨i,.inr x,y⟩

variable (p : Matrix)

private theorem yes {i j : I} {a : Label} (h : p.m i j = a.val) :
    Valid (value p) (pos i j a) :=
  .inl ⟨_,by simp [pos,Nat.testBit_shiftLeft],i,j,a,rfl,h⟩

private theorem no {i j : I} {a : Label} (h : p.m i j ≠ a.val) :
    Valid (value p) (neg i j a) := by
  refine .inr ⟨idx i j a,by simp [neg,Nat.testBit_shiftLeft],?_⟩
  rintro ⟨x,y,d,e,f⟩
  unfold idx at e
  have ex : x = i := by apply Fin.ext; omega
  have ey : y = j := by apply Fin.ext; omega
  subst x y
  exact h (f.trans (by omega))

private theorem two {i j k l : I} {a b : Label}
    (bad : p.m i j = a.val → p.m k l = b.val → False) :
    Valid (value p) (join (neg i j a) (neg k l b)) := by
  by_cases e : p.m i j = a.val
  · exact joinOk (.inr (no p (bad e)))
  · exact joinOk (.inl (no p e))

private theorem soundLine (asym : ∀ i j, Red (p.m i j) → ¬ Red (p.m j i))
    (db : Bank Line) (i : ℕ) (ok : check db i = true)
    (prev : ∀ j, j < i → Valid (value p) (db.read j).cl) :
    Valid (value p) (db.read i).cl := by
  unfold check at ok
  cases eq : db.read i <;> rw [eq] at ok <;> simp only [Line.cl]
  case cover x y =>
    have := p.range x y
    have e : p.m x y = 1 ∨ p.m x y = 2 ∨ p.m x y = 3 ∨ p.m x y = 4 := by omega
    rcases e with e | e | e | e
    · exact joinOk (.inl (joinOk (.inl (yes p e))))
    · exact joinOk (.inl (joinOk (.inr (yes p e))))
    · exact joinOk (.inr (joinOk (.inl (yes p e))))
    · exact joinOk (.inr (joinOk (.inr (yes p e))))
  case unique x y a b =>
    simp only [bne_iff_ne] at ok
    exact two p fun e f ↦ ok (Fin.ext (e.symm.trans f))
  case single x y a b =>
    simp only [decide_eq_true_eq] at ok
    exact two p fun e f ↦ asym x y (by rw [e]; exact ok.1) (by rw [f]; exact ok.2)
  case tri x y z a b c =>
    by_cases e : p.m x y = a.val
    · refine joinOk (.inr (two p fun f g ↦ ?_))
      have t := p.tri x y z
      rw [e,f,g] at t
      simp [t] at ok
    · exact joinOk (.inl (no p e))
  case upper x t => exact no p (p.upper x t)
  case lower x t => exact no p (p.lower x t)
  case early t d x a b =>
    refine two p fun e f ↦ ?_
    have h := p.early t d x
    rw [e,f] at h
    simp [h] at ok
  case late t d x a b =>
    refine two p fun e f ↦ ?_
    have h := p.late t d x
    rw [e,f] at h
    simp [h] at ok
  case first => exact yes p p.first
  case second => exact yes p p.second
  case learn z hints =>
    rw [← show (db.read i).cl = clauseOf 10 z by rw [eq]; rfl]
    exact valid_of_learnedOk (get := fun j ↦ (db.read j).cl) prev ok

/-- A checked list ending in the empty clause forces a pair of mutually
red entries. The two roles need not be consecutive. -/
theorem result (db : Bank Line) (n : ℕ) (ok : allN (n + 1) (check db) = true)
    (last : (db.read n).cl = ⟨0, 0⟩) :
    ∃ i j, Red (p.m i j) ∧ Red (p.m j i) := by
  by_contra! asym
  have valid (i : ℕ) (lt : i < n+1) : Valid (value p) (db.read i).cl := by
    induction i using Nat.strong_induction_on with
    | ind i ih =>
      exact soundLine p asym db i (allN_ok ok lt)
        (fun j e ↦ ih j e (e.trans lt))
  exact not_valid_empty (last ▸ valid n (Nat.lt_succ_self _))

end Proof

end RACatalog.S0N2.RA79.Nine
