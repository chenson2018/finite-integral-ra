/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import Solution.Theory.RA79.Separator
public import Solution.Theory.Bounded

/-!
# Finite rules for a pentagon and six mixed returns

The first five probes form the cycle. The next twelve come in pairs,
a low sample and a middle. The sign from each source to its low
companion determines the last implication in the table.
-/

@[expose] public section
namespace RACatalog.S0N2.RA79.Pentagon

open Cslib.RelationAlgebra Cslib.RelationAlgebra.Bounded

abbrev I := Fin 17
abbrev V := Fin 5
abbrev G := Fin 6
abbrev Label := Fin 5

def high (v : V) : I := ⟨v.val,by omega⟩
def src (t : G) : V := ⟨min t.val 4,by omega⟩
def sign (t : G) : ℕ := if t.val = 2 ∨ t.val = 4 then 1 else 2
def low (t : G) : I := ⟨5 + 2*t.val,by omega⟩
def mid (t : G) : I := ⟨6 + 2*t.val,by omega⟩

def start (t : G) (d : Fin 3) := if d.val = 2 then mid t else high (src t)
def stop (t : G) (d : Fin 3) := if d.val = 1 then mid t else low t
def leg (t : G) (d : Fin 3) := if d.val = 0 then sign t else 3

def banned (i j : I) (a : ℕ) : Prop :=
  (i = j ∧ a < 3) ∨ (j.val < 5 ∧ a = 4) ∨
  (5 ≤ j.val ∧ j.val % 2 = 1 ∧ a = 3) ∨
  (i.val < 5 ∧ j.val < 5 ∧
    ¬ ((j.val = (i.val + 1) % 5 ∨ j.val = (i.val + 4) % 5) ↔ a < 3)) ∨
  (i.val = 0 ∧ j.val = 1 ∧ a ≠ 1)

instance (i j : I) (a : ℕ) : Decidable (banned i j a) := by
  unfold banned
  infer_instance

structure Matrix where
  m : I → I → ℕ
  range : ∀ i j, 0 < m i j ∧ m i j < 5
  allowed : ∀ i j, ¬ banned i j (m i j)
  apart : ∀ i : V, m (high i) (high (i+1)) ≠ m (high i) (high (i+4))
  tri : ∀ i j k, code.cyc (m i j) (m j k) (m i k) = true
  early : ∀ t d i, code.cyc (leg t d) (m (stop t d) i) (m (start t d) i) = true
  late : ∀ t d i, code.cyc (m i (start t d)) (leg t d) (m i (stop t d)) = true
  above : ∀ i j t, Red (m (high i) (mid t)) →
    m (high i) (mid t) = m (high i) (high j) → m (high j) (mid t) = 4
  below : ∀ s t, m (high (src s)) (mid t) = sign s → m (low s) (mid t) = 3

namespace Proof

inductive Line where
  | cover (i j : I)
  | unique (i j : I) (a b : Label)
  | ban (i j : I) (a : Label)
  | split (i : V) (a : Label)
  | tri (i j k : I) (a b c : Label)
  | early (t : G) (d : Fin 3) (i : I) (a b : Label)
  | late (t : G) (d : Fin 3) (i : I) (a b : Label)
  | above (i j : V) (t : G) (a : Label)
  | below (s t : G)
  | learn (clause hints : ℕ)

def signed (s : G) : Label := ⟨sign s,by unfold sign; split <;> decide⟩

def idx (i j : I) (a : Label) := 5 * (17 * i.val + j.val) + a.val
def pos (i j : I) (a : Label) : Clause := ⟨1 <<< idx i j a,0⟩
def neg (i j : I) (a : Label) : Clause := ⟨0,1 <<< idx i j a⟩
def join (p q : Clause) : Clause := ⟨p.pos ||| q.pos,p.neg ||| q.neg⟩

def Line.cl : Line → Clause
  | .cover i j => join (join (pos i j 1) (pos i j 2)) (join (pos i j 3) (pos i j 4))
  | .unique i j a b => join (neg i j a) (neg i j b)
  | .ban i j a => neg i j a
  | .split i a => join (neg (high i) (high (i+1)) a) (neg (high i) (high (i+4)) a)
  | .tri i j k a b c => join (neg i j a) (join (neg j k b) (neg i k c))
  | .early t d i a b => join (neg (stop t d) i a) (neg (start t d) i b)
  | .late t d i a b => join (neg i (start t d) a) (neg i (stop t d) b)
  | .above i j t a => join (neg (high i) (mid t) a)
      (join (neg (high i) (high j) a) (pos (high j) (mid t) 4))
  | .below s t => join (neg (high (src s)) (mid t) (signed s)) (pos (low s) (mid t) 3)
  | .learn z _ => clauseOf 12 z

def check (db : Bank Line) (i : ℕ) : Bool :=
  match db.read i with
  | .unique _ _ a b => a != b
  | .ban x y a => decide (banned x y a)
  | .tri _ _ _ a b c => !code.cyc a b c
  | .early t d _ a b => !code.cyc (leg t d) a b
  | .late t d _ a b => !code.cyc a (leg t d) b
  | .above _ _ _ a => decide (a.val = 1 ∨ a.val = 2)
  | .learn _ hints => learnedOk (fun j ↦ (db.read j).cl) i 15 hints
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

private theorem soundLine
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
  case ban x y a =>
    exact no p fun e ↦ p.allowed x y (e.symm ▸ of_decide_eq_true ok)
  case split x a => exact two p fun e f ↦ p.apart x (e.trans f.symm)
  case tri x y z a b c =>
    by_cases e : p.m x y = a.val
    · refine joinOk (.inr (two p fun f g ↦ ?_))
      have t := p.tri x y z
      rw [e,f,g] at t
      simp [t] at ok
    · exact joinOk (.inl (no p e))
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
  case above x y t a =>
    by_cases e : p.m (high x) (mid t) = a.val
    · apply joinOk
      right
      by_cases f : p.m (high x) (high y) = a.val
      · exact joinOk (.inr (yes p (p.above x y t (by rw [e]; unfold Red; exact of_decide_eq_true ok)
          (e.trans f.symm))))
      exact joinOk (.inl (no p f))
    exact joinOk (.inl (no p e))
  case below s t =>
    by_cases e : p.m (high (src s)) (mid t) = sign s
    · exact joinOk (.inr (yes p (p.below s t e)))
    exact joinOk (.inl (no p e))
  case learn z hints =>
    rw [← show (db.read i).cl = clauseOf 12 z by rw [eq]; rfl]
    exact valid_of_learnedOk (get := fun j ↦ (db.read j).cl) prev ok

include p in
theorem result (db : Bank Line) (n : ℕ) (ok : allN (n + 1) (check db) = true)
    (last : (db.read n).cl = ⟨0, 0⟩) :
    False := by
  have valid (i : ℕ) (lt : i < n+1) : Valid (value p) (db.read i).cl := by
    induction i using Nat.strong_induction_on with
    | ind i ih =>
      exact soundLine p db i (allN_ok ok lt)
        (fun j e ↦ ih j e (e.trans lt))
  exact not_valid_empty (last ▸ valid n (Nat.lt_succ_self _))

end Proof

end RACatalog.S0N2.RA79.Pentagon
