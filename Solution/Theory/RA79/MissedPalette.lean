/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Solution.Theory.RA79.MissedTable
public import Solution.Theory.RA79.FiveColours

/-! # Normalized labels and six witnesses for each ordered pair of high samples -/

@[expose] public section
namespace RACatalog.S0N2.RA79.PageCover.Probe
open Filter Deletion
variable {X : Type*} {M : code.Rep X} {x y m : Probe M} {b : ℕ}

namespace MissedTable

def orient (a b n : ℕ) : Fin 5 :=
  if n = 0 then 0 else if n = a then 1 else if n ≤ 2 then 2 else if n = b then 3 else 4

/-- Orient red by the contact from the high sample to the low sample,
and blue by the direction of the high sample. -/
noncomputable def col (_t : MissedTable x y m b) (p q : X) : Fin 5 :=
  orient (y.L x) b (M.L p q)

variable (t : MissedTable x y m b)

theorem one {p q : X} (h : M.L p q = y.L x) : t.col p q = 1 := by
  have r := t.yx
  unfold Red at r
  unfold col orient
  rw [h,ite_eq_right (by omega),ite_eq_left rfl]

theorem three {p q : X} (h : M.L p q = b) : t.col p q = 3 := by
  have r := t.yx
  have k := t.blue
  unfold Red at r
  unfold col orient
  rw [h,ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_left rfl]

theorem four {p q : X} (h : M.L p q = 7 - b) : t.col p q = 4 := by
  have r := t.yx
  have k := t.blue
  unfold Red at r
  unfold col orient
  rw [h,ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_right (by omega),
    ite_eq_right (by omega)]

theorem red (p q : X) : Red (t.col p q).val ↔ Red (M.L p q) := by
  have r := t.yx
  unfold col orient
  unfold Red at *
  split_ifs <;> simp <;> omega

theorem flip (p q : X) : t.col q p = inv5 (t.col p q) := by
  have law : ∀ i : Fin 5, orient (y.L x) b (code.conv i) = inv5 (orient (y.L x) b i) := by
    rcases t.yx with e|e <;> rcases t.blue with rfl|rfl <;> rw [e] <;> decide +kernel
  unfold col
  rw [M.L_conv sound.lawful p q]
  exact law ⟨_,M.lt p q⟩

theorem tri (p q r : X) : tri5 (t.col p q) (t.col q r) (t.col p r) = true := by
  have law : ∀ i j k : Fin 5, code.cyc i j k = true →
      tri5 (orient (y.L x) b i) (orient (y.L x) b j) (orient (y.L x) b k) = true := by
    rcases t.yx with e|e <;> rcases t.blue with rfl|rfl <;> rw [e] <;> decide +kernel
  exact law ⟨_,M.lt p q⟩ ⟨_,M.lt q r⟩ ⟨_,M.lt p r⟩ (M.cyc p r q)

end MissedTable

structure Witnesses (t : MissedTable x y m b) where
  q : Finset X → Finset X → X
  v : Finset X → Finset X → X
  r : Finset X → Finset X → X
  u : Finset X → Finset X → X
  B : Finset X → Finset X → X
  c : Finset X → Finset X → X
  qY : ∀ᶠ i in U X, ∀ᶠ j in U X, t.col (q i j) (y.val j) = 1
  Yr : ∀ᶠ i in U X, ∀ᶠ j in U X, t.col (y.val j) (r i j) = 1
  qy : ∀ᶠ i in U X, ∀ᶠ j in U X, t.col (q i j) (y.val i) = 3
  ry : ∀ᶠ i in U X, ∀ᶠ j in U X, t.col (r i j) (y.val i) = 3
  Yv : ∀ᶠ i in U X, ∀ᶠ j in U X, t.col (y.val j) (v i j) = 3
  vq : ∀ᶠ i in U X, ∀ᶠ j in U X, t.col (v i j) (q i j) = 3
  Yu : ∀ᶠ i in U X, ∀ᶠ j in U X, t.col (y.val j) (u i j) = 3
  ur : ∀ᶠ i in U X, ∀ᶠ j in U X, t.col (u i j) (r i j) = 3
  qB : ∀ᶠ i in U X, ∀ᶠ j in U X, t.col (q i j) (B i j) = 1
  By : ∀ᶠ i in U X, ∀ᶠ j in U X, t.col (B i j) (y.val i) = 1
  yc : ∀ᶠ i in U X, ∀ᶠ j in U X, t.col (y.val i) (c i j) = 3
  cB : ∀ᶠ i in U X, ∀ᶠ j in U X, t.col (c i j) (B i j) = 3

private theorem MissedTable.pair (t : MissedTable x y m b) (l h : X) :
    ∃ q v r u B c, M.L l h = b →
      t.col q h = 1 ∧ t.col h r = 1 ∧ t.col q l = 3 ∧ t.col r l = 3 ∧
      t.col h v = 3 ∧ t.col v q = 3 ∧ t.col h u = 3 ∧ t.col u r = 3 ∧
      t.col q B = 1 ∧ t.col B l = 1 ∧ t.col l c = 3 ∧ t.col c B = 3 := by
  by_cases e : M.L l h = b
  · have k := t.blue
    have a := t.yx
    have n : h ≠ l := by
      intro eq
      have := (M.eq_zero_iff _ _).mpr eq.symm
      omega
    obtain ⟨q,hq,lq⟩ := bracket M (rr a) (br k) n
    obtain ⟨r,hr,lr⟩ := bracket M a (br k) n
    have ql := (RA79.flip M (br k) lq).trans (bd k)
    have rl := (RA79.flip M (br k) lr).trans (bd k)
    obtain ⟨v,hv,vq⟩ := middle M k (hq.symm ▸ rr a)
    obtain ⟨u,hu,ur⟩ := middle M k (hr.symm ▸ a)
    have ne : q ≠ l := by
      intro eq
      have := (M.eq_zero_iff _ _).mpr eq
      omega
    obtain ⟨B,qB,Bl⟩ := redPath M a ne (fun f ↦ rb a k (f.symm.trans ql))
    obtain ⟨c,lc,cB⟩ := middle M k (reverseRed M (Bl.symm ▸ a))
    exact ⟨q,v,r,u,B,c,fun _ ↦ ⟨t.one ((rev (rr a) hq).trans (rd a)),t.one hr,
      t.three ql,t.three rl,t.three hv,t.three vq,t.three hu,t.three ur,
      t.one qB,t.one Bl,t.three lc,t.three cB⟩⟩
  exact ⟨l,l,l,l,l,l,fun f ↦ (e f).elim⟩

theorem MissedTable.witnesses (t : MissedTable x y m b) : Nonempty (Witnesses t) := by
  choose q v r u B c w using fun i j ↦ t.pair (y.val i) (y.val j)
  refine ⟨q,v,r,u,B,c,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals
    apply (labels y y).mono
    intro i h
    apply h.mono
    intro j e
    obtain ⟨a₁,a₂,a₃,a₄,a₅,a₆,a₇,a₈,a₉,a₁₀,a₁₁,a₁₂⟩ := w i j (e.trans t.yy)
    assumption

end RACatalog.S0N2.RA79.PageCover.Probe
