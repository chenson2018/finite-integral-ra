/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Solution.Theory.RA79.TailIteration

/-!
# Upper sets of points with both signed tails

If a lower point has one signed tail in the separator, the points
above it with both tails have arbitrarily high common red neighbours
in the separator on every finite sample. The new midpoint is blue to
every tested point with both tails, regardless of its position.
-/

@[expose] public section
namespace RACatalog.S0N2.RA79.IndependentCut
open Deletion

variable {X : Type*} {M : code.Rep X} {b d : ℕ} {L W : X → Prop} {p t : X}
  (k : Blue b) (ind : Independent M W) (apart : ∀ q, L q → ¬ W q)

include k ind apart

/-- A point of L above a sufficiently high member of W is blue or
equal to every tested point with both tails. -/
theorem avoid (F : Finset X) :
    ∃ G : Finset X, F ⊆ G ∧ ∀ h, W h → Extreme M G b h →
      ∀ q, L q → M.L h q = b → ∀ x ∈ F, Both M L W b x → ¬ Red (M.L x q) := by
  classical
  have pick (x : X) (a : ℕ) :
      ∃ u, Red a → Both M L W b x → W u ∧ M.L x u = a ∧
        ∀ v, M.L x v = a → M.L u v = b → W v := by
    by_cases g : Red a ∧ Both M L W b x
    · obtain ⟨u,m,e,s⟩ := g.2 a g.1
      exact ⟨u,fun _ _ ↦ ⟨m,e,fun v i j ↦ (s v i j).1⟩⟩
    exact ⟨x,fun r a ↦ (g ⟨r,a⟩).elim⟩
  choose u spec using pick
  let G := F ∪ F.biUnion (fun x ↦ ({u x 1,u x 2} : Finset X))
  refine ⟨G,Finset.subset_union_left,fun h w hi q l hq x m a r ↦ ?_⟩
  have mem : u x (M.L x q) ∈ G := by
    refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨x,m,?_⟩)
    rcases r with e|e <;> simp [e]
  obtain ⟨n,e,s⟩ := spec x _ r a
  have uh := (hi _ mem).resolve_left (ind _ _ n w)
  exact apart q l (s q rfl (step M k uh hq (comparable M r e rfl)))

theorem upperContacts (r : Red d) (pt : M.L p t = d)
    (tail : ∀ h, M.L p h = d → M.L t h = b → W h ∧
      ∀ q, M.L h q = b → M.L q p = b → L q) (F : Finset X) :
    ∃ h q, W h ∧ Extreme M F b h ∧ M.L p h = d ∧ M.L t h = b ∧
      L q ∧ M.L h q = b ∧ M.L q p = b ∧
      ∀ x ∈ F, Both M L W b x → ¬ Red (M.L x q) ∧
        (M.L p x = b → M.L q x = b ∧ Red (M.L x h)) := by
  classical
  obtain ⟨G,sub,rule⟩ := avoid k ind apart F
  obtain ⟨h,ph,top⟩ := extreme M r k p (insert t G)
  have th := (top t (by simp)).resolve_left (comparable M r pt ph)
  obtain ⟨w,mid⟩ := tail h ph th
  have hi : Extreme M G b h := fun x m ↦ top x (Finset.mem_insert_of_mem m)
  obtain ⟨q,hq,qp⟩ := middle M k (reverseRed M (ph.symm ▸ r))
  have l := mid q hq qp
  refine ⟨h,q,w,fun x m ↦ hi x (sub m),ph,th,l,hq,qp,fun x m a ↦ ?_⟩
  have nr := rule h w hi q l hq x m a
  refine ⟨nr,fun px ↦ ?_⟩
  have qx := step M k qp px fun e ↦ nr (reverseRed M e)
  exact ⟨qx,(hi x (sub m)).resolve_right fun xh ↦ tri k xh hq qx⟩

/-- Each upper set within the points with both tails is a block. -/
theorem upperBlock (a : Both M L W b p) :
    Block M (fun x ↦ Both M L W b x ∧ M.L p x = b) := by
  classical
  obtain ⟨t,_,pt,tail⟩ := a 1 (.inl rfl)
  choose h q m using upperContacts k ind apart (.inl rfl) pt tail
  refine limitBlock M (f := Filter.atTop) h ?_
  rintro x ⟨a,px⟩
  exact (Filter.eventually_ge_atTop ({x} : Finset X)).mono fun F sub ↦
    ((m F).2.2.2.2.2.2.2 x (sub (Finset.mem_singleton_self _)) a).2 px |>.2


/-- A nonempty set closed under late returns has common blue
predecessors inside itself for every finite sample. -/
theorem lowerBound {A : X → Prop} (start : ∃ x, A x)
    (closed : ∀ p, A p → Both M L W b p ∧
      ∀ d, Red d → ∃ t, W t ∧ M.L p t = d ∧
        ∀ h, M.L p h = d → M.L t h = b → W h ∧
          ∀ q, M.L h q = b → M.L q p = b → A q)
    (inside : ∀ p, A p → L p) (F : Finset X) :
    ∃ q, A q ∧ ∀ x ∈ F, A x → M.L q x = b := by
  classical
  have below (p) (a : A p) (T : Finset X) :
      ∃ q, A q ∧ M.L q p = b ∧ ∀ x ∈ T, A x → ¬ Red (M.L q x) := by
    obtain ⟨t,_,pt,tail⟩ := (closed p a).2 1 (.inl rfl)
    obtain ⟨G,_,rule⟩ := avoid k ind apart T
    obtain ⟨h,ph,top⟩ := extreme M (.inl rfl) k p (insert t G)
    obtain ⟨w,m⟩ := tail h ph ((top t (by simp)).resolve_left (comparable M (.inl rfl) pt ph))
    obtain ⟨q,hq,qp⟩ := middle M k (reverseRed M (.inl ph))
    have u := m q hq qp
    have nr := rule h w (fun x i ↦ top x (Finset.mem_insert_of_mem i)) q (inside q u) hq
    exact ⟨q,u,qp,fun x i g v ↦ nr x i (closed x g).1 (reverseRed M v)⟩
  induction F using Finset.induction_on with
  | empty =>
    obtain ⟨p,a⟩ := start
    exact ⟨p,a,by simp⟩
  | @insert x F _ ih =>
    obtain ⟨p,a,e⟩ := ih
    obtain ⟨q,u,qp,n⟩ := below p a (insert x F)
    have old (y) (i : y ∈ F) (v : A y) :=
      step M k qp (e y i v) (n y (Finset.mem_insert_of_mem i) v)
    by_cases done : A x → M.L q x = b
    · exact ⟨q,u,by rw [Finset.forall_mem_insert]; exact ⟨done,old⟩⟩
    push Not at done
    obtain ⟨s,g,sx,avoid'⟩ := below x done.1 (insert q F)
    have sq : M.L s q = b := by
      by_cases eq : q = x
      · rwa [eq]
      have lim : M.L q x < 5 := M.lt _ _
      have nz := mt (M.eq_zero_iff _ _).mp eq
      have nr := n x (by simp) done.1
      have xq := (flip M (br k) (show M.L q x = 7 - b by
        unfold Blue Red at *; omega)).trans (bd k)
      exact step M k sx xq (avoid' q (by simp) u)
    refine ⟨s,g,?_⟩
    rw [Finset.forall_mem_insert]
    exact ⟨fun _ ↦ sx,fun y i v ↦ step M k sq (old y i v)
      (avoid' y (Finset.mem_insert_of_mem i) v)⟩

/-- In the four-colour upper side case, all the iterated lower
points together form a single rich block. -/
theorem richIteration {H : X → Prop} (cov : ∀ x, L x ∨ H x ∨ W x)
    (cut : ∀ x y, H x → L y → M.L x y ≠ b)
    {x y z} (lx : L x) (c : W y) (hx : y ≠ x) (hz : H z) (nz : y ≠ z)
    (four : ¬ ColoursOn M H 3) :
    ∃ G : Finset X, Set.Infinite {p | Between M L W b G p} ∧
      Block M (Between M L W b G) ∧ ∀ F : Finset X,
        ∃ h, W h ∧ Extreme M F b h ∧ ∀ x ∈ F, Between M L W b G x → Red (M.L x h) := by
  classical
  obtain ⟨G,inf,closed⟩ := iteration k cov cut ind lx c hx hz nz four
  have get (F : Finset X) :
      ∃ h, W h ∧ Extreme M F b h ∧ ∀ x ∈ F, Between M L W b G x → Red (M.L x h) := by
    obtain ⟨p,a,low⟩ := lowerBound k ind apart inf.nonempty closed (fun _ t ↦ t.1) F
    obtain ⟨t,_,pt,tail⟩ := (closed p a).1 1 (.inl rfl)
    obtain ⟨h,_,w,hi,_,_,_,_,_,m⟩ := upperContacts k ind apart (.inl rfl) pt tail F
    exact ⟨h,w,hi,fun x i e ↦ ((m x i (closed x e).1).2 (low x i e)).2⟩
  choose h m using get
  refine ⟨G,inf,limitBlock M (f := Filter.atTop) h ?_,fun F ↦ ⟨h F,m F⟩⟩
  intro x a
  exact (Filter.eventually_ge_atTop ({x} : Finset X)).mono fun F sub ↦
    (m F).2.2 x (sub (Finset.mem_singleton_self _)) a

end RACatalog.S0N2.RA79.IndependentCut
