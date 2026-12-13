/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Solution.Theory.RA79.DeletionEnds

/-!
# A uniform bound on the radius after deleting a block

An ultraproduct of counterexamples would have no end component in either
direction. Each path in the ultraproduct transfers with its actual length.
-/

@[expose] public section
namespace RACatalog.S0N2.RA79

open Filter Deletion Cslib.RelationAlgebra
universe u

/-- A path of length n with all steps outside A. -/
inductive OutsideWalk {X : Type*} (M : code.Rep X) (A : X → Prop) (b : ℕ) (x : X) :
    ℕ → X → Prop
  | nil : OutsideWalk M A b x 0 x
  | snoc {n y z} : OutsideWalk M A b x n y → ¬ A y → ¬ A z →
      (Red (M.L y z) ∨ M.L y z = b) → OutsideWalk M A b x (n+1) z

/-- A single root and direction work for every target, with a common
bound on the lengths of the paths. -/
def Radius {X : Type*} (M : code.Rep X) (A : X → Prop) (n : ℕ) :=
  ∃ b, Blue b ∧ ∃ x, ¬ A x ∧ ∀ y, ¬ A y → ∃ l ≤ n, OutsideWalk M A b x l y

namespace Deletion.Product
noncomputable section

variable {X : ℕ → Type u}
abbrev U : Ultrafilter ℕ := Ultrafilter.of atTop
abbrev F : Filter ℕ := U

def rel (X : ℕ → Type u) : Setoid (∀ n, X n) where
  r x y := ∀ᶠ n in F, x n = y n
  iseqv := ⟨fun _ ↦ Eventually.of_forall fun _ ↦ rfl,
    fun h ↦ h.mono fun _ p ↦ p.symm,
    fun h k ↦ (h.and k).mono fun _ p ↦ p.1.trans p.2⟩

abbrev Point (X : ℕ → Type u) := Quotient (rel X)
abbrev put (s : ∀ n, X n) : Point X := Quotient.mk (rel X) s

theorem out (s : ∀ n, X n) : ∀ᶠ n in F, (put s).out n = s n :=
  Quotient.exact (Quotient.out_eq (put s))

variable (M : ∀ n, code.Rep (X n)) (A : ∀ n, X n → Prop)
  {x y : Point X} {b : ℕ}

theorem pick (x y : Point X) : ∃ a : Fin 5,
    ∀ᶠ n in F, (M n).L (x.out n) (y.out n) = a.val :=
  Ultrafilter.eventually_exists_iff.mp
    (Eventually.of_forall fun n ↦ ⟨⟨_,(M n).lt _ _⟩,rfl⟩)

def label (x y : Point X) := (pick M x y).choose.val

theorem hit (x y : Point X) :
    ∀ᶠ n in F, (M n).L (x.out n) (y.out n) = label M x y :=
  (pick M x y).choose_spec

def network : code.Rep (Point X) where
  L := label M
  lt x y := (pick M x y).choose.isLt
  eq_zero_iff x y := by
    constructor
    · intro e
      have m : ∀ᶠ n in F, x.out n = y.out n :=
        (hit M x y).mono fun n h ↦ ((M n).eq_zero_iff _ _).mp (h.trans e)
      have q : put x.out = put y.out := Quotient.sound m
      exact (Quotient.out_eq x).symm.trans (q.trans (Quotient.out_eq y))
    · rintro rfl
      obtain ⟨n,h⟩ := (hit M x x).exists
      exact h.symm.trans ((M n).L_self _)
  cyc x y z := by
    obtain ⟨n,p,q,r⟩ := ((hit M x z).and ((hit M z y).and (hit M x y))).exists
    rw [← p,← q,← r]
    exact (M n).cyc _ _ _
  wit x y a b al bl legal := by
    have choose (n) : ∃ z, (M n).L (x.out n) (y.out n) = label M x y →
        (M n).L (x.out n) z = a ∧ (M n).L z (y.out n) = b := by
      by_cases h : (M n).L (x.out n) (y.out n) = label M x y
      · obtain ⟨z,p⟩ := (M n).wit _ _ a b al bl (by rw [h]; exact legal)
        exact ⟨z,fun _ ↦ p⟩
      exact ⟨x.out n,fun e ↦ (h e).elim⟩
    choose z spec using choose
    obtain ⟨n,m,t,p,q⟩ := ((hit M x y).and ((out z).and
      ((hit M x (put z)).and (hit M (put z) y)))).exists
    rw [t] at p q
    exact ⟨put z,p.symm.trans (spec n m).1,q.symm.trans (spec n m).2⟩

def part (x : Point X) := ∀ᶠ n in F, A n (x.out n)

theorem outside (p : ¬ part A x) : ∀ᶠ n in F, ¬ A n (x.out n) :=
  Ultrafilter.frequently_iff_eventually.mp (by
    change ¬ ∀ᶠ n in F, ¬ ¬ A n (x.out n)
    simpa [part] using p)

theorem block (h : ∀ n, Block (M n) (A n)) : Block (network M) (part A) := by
  intro x hx
  have choices : ∀ᶠ n in F, ∃ a : Fin 3, Red a.val ∧
      ∀ y, A n y → (M n).L (x.out n) y ≠ a.val := by
    apply (show ∀ᶠ n in F, A n (x.out n) from hx).mono
    intro n e
    obtain ⟨d,r,k⟩ := h n _ e
    exact ⟨⟨d,by unfold Red at r; omega⟩,r,k⟩
  obtain ⟨a,m⟩ := Ultrafilter.eventually_exists_iff.mp choices
  obtain ⟨_,r,_⟩ := m.exists
  refine ⟨a.val,r,fun y hy e ↦ ?_⟩
  obtain ⟨n,p,u,v⟩ := (m.and ((show ∀ᶠ n in F, A n (y.out n) from hy).and
    (hit M x y))).exists
  exact p.2 _ u (v.trans e)

theorem transfer (p : OutsidePath (network M) (part A) b x y) :
    ∃ l, ∀ᶠ n in F, OutsideWalk (M n) (A n) b (x.out n) l (y.out n) := by
  induction p with
  | refl => exact ⟨0,Eventually.of_forall fun _ ↦ .nil⟩
  | @tail y z _ edge ih =>
    obtain ⟨l,walk⟩ := ih
    obtain ⟨v,w,q⟩ := edge
    refine ⟨l+1,(walk.and ((outside A v).and ((outside A w).and
      (hit M y z)))).mono ?_⟩
    rintro n ⟨m,u,t,e⟩
    exact .snoc m u t (by rw [e]; exact q)

theorem someRadius (o : ∀ n, Nonempty (X n)) (h : ∀ n, Block (M n) (A n)) :
    ∃ n, Radius (M n) (A n) n := by
  classical
  have : Nonempty (Point X) := ⟨put (fun n ↦ Classical.choice (o n))⟩
  obtain ⟨b,k,x,u,r⟩ := endExists (block M A h)
  by_contra! no
  have bad (n) : ∃ y, ¬ A n (x.out n) →
      ¬ A n y ∧ ∀ l ≤ n, ¬ OutsideWalk (M n) (A n) b (x.out n) l y := by
    by_cases p : A n (x.out n)
    · exact ⟨x.out n,fun s ↦ (s p).elim⟩
    by_contra! t
    exact no n ⟨b,k,x.out n,p,fun y v ↦ (t y).2 v⟩
  choose y spec using bad
  have m := outside A u
  have v : ¬ part A (put y) := by
    intro e
    obtain ⟨n,a,s,t⟩ := (m.and ((out y).and e)).exists
    exact (spec n a).1 (s ▸ t)
  obtain ⟨l,w⟩ := transfer M A (r _ v)
  have big : ∀ᶠ n in F, l ≤ n :=
    (eventually_ge_atTop l).filter_mono (Ultrafilter.of_le _)
  obtain ⟨n,a,s,e,t⟩ := (m.and ((out y).and (big.and w))).exists
  exact (spec n a).2 l e (by rwa [s] at t)

end
end Deletion.Product

/-- The bound is uniform across all coded representations and all blocks. -/
theorem deletionBound :
    ∃ n : ℕ, ∀ (X : Type u), Nonempty X → ∀ (M : code.Rep X) (A : X → Prop),
      Block M A → Radius M A n := by
  by_contra! fail
  choose X o M A h bad using fail
  obtain ⟨n,p⟩ := Deletion.Product.someRadius M A o h
  exact bad n p

/-- Points with bounded distances to every target outside A. -/
def BoundedRoots {X : Type*} (M : code.Rep X) (A : X → Prop) (b n : ℕ) : Set X :=
  {x | ¬ A x ∧ ∀ y, ¬ A y → ∃ l ≤ n, OutsideWalk M A b x l y}

variable {X : Type u} {M : code.Rep X} {A : X → Prop} {n b : ℕ} {x y z : X}

theorem OutsideWalk.cons (u : ¬ A x) (v : ¬ A y)
    (e : Red (M.L x y) ∨ M.L x y = b) (w : OutsideWalk M A b y n z) :
    OutsideWalk M A b x (n+1) z := by
  induction w with
  | nil => exact .snoc .nil u v e
  | snoc _ p q r ih => exact .snoc ih p q r

theorem BoundedRoots.extend (h : x ∈ BoundedRoots M A b n) (v : ¬ A y)
    (e : Red (M.L y x) ∨ M.L y x = b) : y ∈ BoundedRoots M A b (n+1) := by
  refine ⟨v,fun z u ↦ ?_⟩
  obtain ⟨l,m,w⟩ := h.2 z u
  exact ⟨l+1,Nat.succ_le_succ m,w.cons v h.1 e⟩

/-- One extra step gives infinitely many roots with a common bound. -/
theorem BoundedRoots.infinite (a : Block M A) (k : Blue b)
    (h : x ∈ BoundedRoots M A b n) : (BoundedRoots M A b (n+1)).Infinite := by
  classical
  intro fin
  obtain ⟨t,d,r,miss⟩ : ∃ t d, Red d ∧ ∀ y, A y → M.L t y ≠ d := by
    by_cases e : ∃ t, A t
    · obtain ⟨t,m⟩ := e
      exact ⟨t,a t m⟩
    exact ⟨x,1,.inl rfl,fun y m ↦ (e ⟨y,m⟩).elim⟩
  obtain ⟨y,ty,lo⟩ := extreme M r (br k) t (insert x fin.toFinset)
  have v : ¬ A y := fun m ↦ miss y m ty
  have p : Red (M.L y x) ∨ M.L y x = b := by
    rcases lo x (by simp) with q|q
    · exact .inl (reverseRed M q)
    exact .inr ((flip M (br k) q).trans (bd k))
  have w := lo y (Finset.mem_insert_of_mem (fin.mem_toFinset.mpr (extend h v p)))
  rw [M.L_self] at w
  unfold Red Blue at *
  omega

/-- Even after removing any finite exceptions, the roots obtained with two
additional steps cannot all belong to a block. -/
theorem BoundedRoots.notBlock (a : Block M A) (k : Blue b)
    (h : x ∈ BoundedRoots M A b n) (F : Finset X) :
    ¬ Block M (fun y ↦ y ∈ BoundedRoots M A b (n+2) ∧ y ∉ F) := by
  intro w
  have fin : Set.Finite {y | y ∈ BoundedRoots M A b (n+1) ∧ y ∉ F} := by
    apply finiteSide M F _ a
    rintro y ⟨v,o⟩
    have vy : y ∈ BoundedRoots M A b (n+2) := by
      refine ⟨v.1,fun z t ↦ ?_⟩
      obtain ⟨l,m,s⟩ := v.2 z t
      exact ⟨l,Nat.le_succ_of_le m,s⟩
    obtain ⟨d,r,m⟩ := w y ⟨vy,o⟩
    exact ⟨d,r,fun z yz ↦ or_iff_not_imp_left.mpr fun oz ↦ by_contra fun vz ↦
      m z ⟨extend v vz (.inl (reverseRed M (yz.symm ▸ r))),oz⟩ yz⟩
  apply infinite a k h
  exact (fin.union F.finite_toSet).subset fun y hy ↦ by
    by_cases p : y ∈ F
    · exact .inr p
    exact .inl ⟨hy,p⟩

theorem catalogDeletionBound :
    ∃ n : ℕ, ∀ (X : Type u) (N : AtomicNetwork ra79 X) (sat : N.Saturated),
      Nonempty X → ∀ (A : X → Prop), Block (sound.repOfNetwork sat) A →
      ∃ b, Blue b ∧ (BoundedRoots (sound.repOfNetwork sat) A b n).Infinite := by
  obtain ⟨n,p⟩ := deletionBound.{u}
  refine ⟨n+1,fun X N sat o A h ↦ ?_⟩
  obtain ⟨b,k,x,v,w⟩ := p X o _ _ h
  exact ⟨b,k,BoundedRoots.infinite h k (n := n) (x := x) ⟨v,w⟩⟩

end RACatalog.S0N2.RA79
