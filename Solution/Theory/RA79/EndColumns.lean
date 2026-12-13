/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Solution.Theory.RA79.ReciprocalEnd
public import Solution.Theory.RA79.Four

/-! # Alternation along a blue chain and signed columns at an end -/

@[expose] public section
namespace RACatalog.S0N2.RA79
open Filter Deletion PageCover PageCover.Probe PageCover.Probe.Reciprocal
variable {X : Type*} {M : code.Rep X} {a b : ℕ}

/-- A fixed point sees two different labels along one interleaved blue chain. -/
def Alternates (M : code.Rep X) (b : ℕ) :=
  ∃ (z : X) (c d : ℕ) (x y : ℕ → X), c ≠ d ∧
    (∀ i, M.L z (x i) = c ∧ M.L z (y i) = d ∧ M.L (x i) (y i) = b) ∧
    ∀ i j, i < j → M.L (x i) (x j) = b ∧ M.L (x i) (y j) = b ∧
      M.L (y i) (x j) = b ∧ M.L (y i) (y j) = b

namespace EndColumn
noncomputable section
variable {s t : Probe M}

def atPoint (M : code.Rep X) (x : X) : Probe M := ⟨fun _ ↦ x⟩

def col (s : Probe M) (x : X) := (atPoint M x).L s

theorem read (s : Probe M) (x : X) :
    ∀ᶠ i in U X, M.L x (s.val i) = col s x :=
  (labels (atPoint M x) s).exists.choose_spec

theorem values (g : Far t b) (s : Probe M) : Red (s.L t) ∨ s.L t = b := by
  obtain ⟨i,e⟩ := (labels s t).exists
  obtain ⟨_,h,u⟩ := (e.and (g {s.val i})).exists
  rw [← h]
  exact u _ (Finset.mem_singleton_self _)

theorem diag (k : Blue b) (g : Far t b) : t.L t = b :=
  (values g t).resolve_left fun r ↦ rb r (freshBlue (g.fresh k)) rfl

/-- Interleave two probes while keeping any common eventual condition. -/
theorem interleaveOn (k : Blue b) (f : Far s b) (g : Far t b)
    (a : ¬ Red (s.L t)) (d : ¬ Red (t.L s)) (z : X)
    (D : X → Prop) (ds : ∀ᶠ i in U X, D (s.val i)) (dt : ∀ᶠ i in U X, D (t.val i)) :
    ∃ x y : ℕ → X, (∀ i, D (x i) ∧ D (y i)) ∧
      (∀ i, M.L z (x i) = col s z ∧ M.L z (y i) = col t z ∧ M.L (x i) (y i) = b) ∧
      ∀ i j, i < j → M.L (x i) (x j) = b ∧ M.L (x i) (y j) = b ∧
        M.L (y i) (x j) = b ∧ M.L (y i) (y j) = b := by
  classical
  let B (x : X) (p : Probe M) := ∀ᶠ j in U X, M.L x (p.val j) = b
  let R (x : X) := B x s ∧ B x t
  have regular (p : Probe M) (l : p.L s = b) (r : p.L t = b) :
      ∀ᶠ i in U X, R (p.val i) := by
    exact ((labels p s).and (labels p t)).mono fun _ h ↦
      ⟨h.1.mono fun _ e ↦ e.trans l,h.2.mono fun _ e ↦ e.trans r⟩
  have hs := regular s (diag k f) ((values g s).resolve_left a)
  have ht := regular t ((values f t).resolve_left d) (diag k g)
  let good (p : X × X) := R p.1 ∧ R p.2 ∧ (D p.1 ∧ D p.2) ∧ M.L z p.1 = col s z ∧
    M.L z p.2 = col t z ∧ M.L p.1 p.2 = b
  let rel (p q : X × X) := M.L p.1 q.1 = b ∧ M.L p.1 q.2 = b ∧
    M.L p.2 q.1 = b ∧ M.L p.2 q.2 = b
  have more (F : Finset (X × X)) (h : ∀ p ∈ F, good p) :
      ∃ q, good q ∧ ∀ p ∈ F, rel p q := by
    have c : ∀ᶠ i in U X, ∀ p ∈ F, M.L p.1 (s.val i) = b ∧ M.L p.2 (s.val i) = b :=
      (eventually_all_finset F).mpr fun p m ↦ ((h p m).1.1).and (h p m).2.1.1
    have e : ∀ᶠ i in U X, ∀ p ∈ F, M.L p.1 (t.val i) = b ∧ M.L p.2 (t.val i) = b :=
      (eventually_all_finset F).mpr fun p m ↦ ((h p m).1.2).and (h p m).2.1.2
    obtain ⟨i,r,l,u,bx⟩ := (hs.and ((read s z).and (c.and ds))).exists
    obtain ⟨j,w,m,v,y,byx⟩ := (ht.and ((read t z).and (e.and (r.2.and dt)))).exists
    exact ⟨(s.val i,t.val j),⟨r,w,⟨bx,byx⟩,l,m,y⟩,
      fun p h ↦ ⟨(u p h).1,(v p h).1,(u p h).2,(v p h).2⟩⟩
  obtain ⟨p,h,e⟩ := exists_seq_of_forall_finset_exists good rel more
  exact ⟨fun i ↦ (p i).1,fun i ↦ (p i).2,fun i ↦ (h i).2.2.1,fun i ↦ (h i).2.2.2,e⟩

/-- If both orders of sampling are blue we can interleave the two probes. -/
theorem interleave (k : Blue b) (f : Far s b) (g : Far t b)
    (a : ¬ Red (s.L t)) (d : ¬ Red (t.L s)) (z : X) :
    ∃ x y : ℕ → X,
      (∀ i, M.L z (x i) = col s z ∧ M.L z (y i) = col t z ∧ M.L (x i) (y i) = b) ∧
      ∀ i j, i < j → M.L (x i) (x j) = b ∧ M.L (x i) (y j) = b ∧
        M.L (y i) (x j) = b ∧ M.L (y i) (y j) = b := by
  obtain ⟨x,y,_,h,e⟩ := interleaveOn k f g a d z (fun _ ↦ True)
    (Eventually.of_forall fun _ ↦ trivial) (Eventually.of_forall fun _ ↦ trivial)
  exact ⟨x,y,h,e⟩

theorem equal (k : Blue b) (n : ¬ Alternates M b) (f : Far s b) (g : Far t b)
    (a : ¬ Red (s.L t)) (d : ¬ Red (t.L s)) : col s = col t := by
  classical
  funext z
  by_contra ne
  apply n
  obtain ⟨x,y,u,v⟩ := interleave k f g a d z
  exact ⟨z,_,_,x,y,ne,u,v⟩

/-- Two different columns at one end. Both orders of sampling across them are blue. -/
def Interleaving (M : code.Rep X) (b : ℕ) :=
  Blue b ∧ ∃ s t : Probe M, Far s b ∧ Far t b ∧ s.L t = b ∧ t.L s = b ∧ col s ≠ col t

theorem Interleaving.alternates (h : Interleaving M b) : Alternates M b := by
  obtain ⟨k,s,t,f,g,l,r,d⟩ := h
  by_contra n
  exact d (equal k n f g (fun e ↦ rb e k l) (fun e ↦ rb e k r))

theorem agree (k : Blue b) (n : ¬ Interleaving M b) (f : Far s b) (g : Far t b)
    (a : ¬ Red (s.L t)) (d : ¬ Red (t.L s)) : col s = col t :=
  by_contra fun ne ↦ n ⟨k,s,t,f,g,(values g s).resolve_left a,(values f t).resolve_left d,ne⟩

theorem unique (k : Blue b) (n : ¬ Interleaving M b) (f : Far s b) (g : Far t b)
    (p : Probe M) (r : Red a) (u : p.L s = a) (v : p.L t = a) : col s = col t := by
  have miss {x y : Probe M} (l : p.L x = a) (m : p.L y = a) : ¬ Red (x.L y) := by
    intro h
    have eq := (cycle (l.symm ▸ r) (m.symm ▸ r) h).1
    unfold Red at r
    omega
  exact agree k n f g (miss u v) (miss v u)

end
end EndColumn
end RACatalog.S0N2.RA79
