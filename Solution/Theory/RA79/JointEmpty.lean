/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Solution.Theory.RA79.JointPalette

/-! # Recurrent points when all types are empty -/

@[expose] public section
namespace RACatalog.S0N2.RA79.IndependentCut
open Deletion Filter
variable {X : Type*} {M : code.Rep X} {b d : ℕ} {L H W : X → Prop} {x y z i j p : X}
  (k : Blue b) (cov : ∀ x, L x ∨ H x ∨ W x)
  (cut : ∀ x y, H x → L y → M.L x y ≠ b) (ind : Independent M W)
  (apart : ∀ q, L q → ¬ W q) (disj : ∀ q, H q → ¬ W q)
  (wy : W y) (hz : H z) (lx : L x)
  (few : ¬ OftenBetween M L W b (Both M L W b))


def Core (M : code.Rep X) (H W : X → Prop) (b : ℕ) (i : X) :=
  H i ∧ Repeat M W b i i

include k cov cut ind apart disj wy hz lx

theorem coreExists : ∃ i, Core M H W b i := by
  classical
  have swap (u) : H u ∨ L u ∨ W u := by have := cov u; tauto
  have rc (s t) (l : L s) (h : H t) (e : M.L s t = 7 - b) :=
    cut t s h l ((flip M (br k) e).trans (bd k))
  obtain ⟨o,_,ho,_,hit⟩ := manyExits M (br k) swap rc ind hz wy
    (fun e ↦ disj z hz (e ▸ wy)) ∅
  obtain ⟨i,hi,oi⟩ := hit 1 (.inl rfl)
  obtain ⟨j,hj,oj⟩ := hit 2 (.inr rfl)
  by_contra bad
  have never (v) (h : H v) := show FinalRed M W b v from
    by_contra fun n ↦ bad ⟨v,h,(recurrence k cov cut ind apart disj lx wy hz v).mpr n⟩
  obtain ⟨u,wu,a⟩ := never o ho
  obtain ⟨s,ws,c⟩ := never i hi
  obtain ⟨t,wt,e⟩ := never j hj
  obtain ⟨_,_,⟨w,ww,top,_⟩,_⟩ := (infiniteBetween k cov cut ind lx wy
    (fun e ↦ apart _ lx (e ▸ wy)) hz (fun e ↦ disj _ hz (e ▸ wy)) {u,s,t}).nonempty
  exact BlockPath (neighbourhood M w) (.inl rfl) (rev (.inr rfl) oj) oi
    (e _ ww ((top _ (by simp)).resolve_left (ind _ _ wt ww)))
    (a _ ww ((top _ (by simp)).resolve_left (ind _ _ wu ww)))
    (c _ ww ((top _ (by simp)).resolve_left (ind _ _ ws ww)))

def EmptyTypes (M : code.Rep X) (H W : X → Prop) (b : ℕ) :=
  ∀ i, Core M H W b i → ∀ d, Red d → ¬ Returns M H W (7 - b) d i

variable (empty : EmptyTypes M H W b)

include empty in
omit hz in
theorem coreCross (a : Core M H W b i) (c : Core M L W (7 - b) p) :
    ¬ Red (M.L p i) := by
  have swap (u) : H u ∨ L u ∨ W u := by have := cov u; tauto
  have rc (s t) (l : L s) (h : H t) (e : M.L s t = 7 - b) :=
    cut t s h l ((flip M (br k) e).trans (bd k))
  intro e
  exact empty i a _ (reverseRed M e)
    ((upperIff (br k) swap rc ind disj apart wy lx a.1 c.1 (reverseRed M e)).mp c.2)

omit hz in
theorem missingAt (g : Core M L W (7 - b) p)
    (cross : ∀ i, Core M H W b i → ¬ Red (M.L p i))
    (r : Red d) (a : H i) (miss : ¬ Returns M H W (7 - b) d i) :
    ∃ q, H q ∧ M.L i q = d ∧ ¬ Repeat M W b q q := by
  have swap (u) : H u ∨ L u ∨ W u := by have := cov u; tauto
  have rc (s t) (l : L s) (h : H t) (e : M.L s t = 7 - b) :=
    cut t s h l ((flip M (br k) e).trans (bd k))
  obtain ⟨t,wt,rule⟩ := missingAbove (br k) swap rc ind disj apart wy lx a r miss
  obtain ⟨w,ww,top,pw,_⟩ := g.2 {t}
  obtain ⟨q,iq,wq⟩ := bracket M r (br k) (show i ≠ w from fun e ↦ disj _ a (e.symm ▸ ww))
  have h := rule w ww ((top _ (by simp)).resolve_left (ind _ _ wt ww)) _ iq wq
  exact ⟨q,h,iq,fun rep ↦ rc _ _ g.1 h (step M (br k) pw wq
    (cross _ ⟨h,rep⟩))⟩

/-- Every missing sign is witnessed inside the same side at a
nonrecurrent neighbour, if recurrent points across the cut are nonred. -/
theorem missingNeighbour
    (cross : ∀ i p, Core M H W b i → Core M L W (7 - b) p → ¬ Red (M.L p i))
    (r : Red d) (a : H i) (miss : ¬ Returns M H W (7 - b) d i) :
    ∃ q, H q ∧ M.L i q = d ∧ ¬ Repeat M W b q q := by
  have swap (u) : H u ∨ L u ∨ W u := by have := cov u; tauto
  have rc (s t) (l : L s) (h : H t) (e : M.L s t = 7 - b) :=
    cut t s h l ((flip M (br k) e).trans (bd k))
  obtain ⟨p,g⟩ := coreExists (br k) swap rc ind disj apart wy lx hz
  exact missingAt k cov cut ind apart disj wy lx g (fun j c ↦ cross j p c g) r a miss

include empty

theorem coreNeighbour (r : Red d) (a : Core M H W b i) :
    ∃ q, H q ∧ M.L i q = d ∧ ¬ Repeat M W b q q :=
  missingNeighbour k cov cut ind apart disj wy hz lx
    (fun _ _ ↦ coreCross k cov cut ind apart disj wy lx empty) r a.1 (empty i a d r)

theorem coreJoint (a : Core M H W b i) (c : Core M H W b j) :
    Repeat M W b i j := by
  obtain ⟨u,_,ju,n⟩ := coreNeighbour k cov cut ind apart disj wy hz lx empty (.inr rfl) c
  obtain ⟨v,_,jv,m⟩ := coreNeighbour k cov cut ind apart disj wy hz lx empty (.inl rfl) c
  by_contra e
  exact BlockPath (outsideJoint a.2) (.inl rfl) (rev (.inr rfl) ju) jv (notJoint n) e (notJoint m)

include few in
theorem coreIndependent : Independent M (Core M H W b) := by
  intro i j a c
  exact (jointType k cov cut ind apart disj wy hz lx few a.1 c.1
    (coreJoint k cov cut ind apart disj wy hz lx empty a c)).1

omit empty in
theorem stableOfPath {u v : X} (iu : M.L i u = 2) (iv : M.L i v = 1)
    (n : ¬ Repeat M W b u u) (m : ¬ Repeat M W b v v) :
    ∃ E : Finset X, ∀ w, W w → Extreme M E b w → M.L i w = b := by
  classical
  have final (q) (f : ¬ Repeat M W b q q) : FinalRed M W b q :=
    by_contra fun h ↦ f ((recurrence k cov cut ind apart disj lx wy hz q).mpr h)
  obtain ⟨s,ws,c⟩ := final _ n
  obtain ⟨t,wt,e⟩ := final _ m
  refine ⟨{s,t,i},fun w ww top ↦ (top i (by simp)).resolve_left fun r ↦ ?_⟩
  exact BlockPath (neighbourhood M w) (.inl rfl) (rev (.inr rfl) iu) iv
    (c _ ww ((top _ (by simp)).resolve_left (ind _ _ ws ww))) r
    (e _ ww ((top _ (by simp)).resolve_left (ind _ _ wt ww)))

theorem coreStable (a : Core M H W b i) :
    ∃ E : Finset X, ∀ w, W w → Extreme M E b w → M.L i w = b := by
  classical
  obtain ⟨u,_,iu,n⟩ := coreNeighbour k cov cut ind apart disj wy hz lx empty (.inr rfl) a
  obtain ⟨v,_,iv,m⟩ := coreNeighbour k cov cut ind apart disj wy hz lx empty (.inl rfl) a
  exact stableOfPath k cov cut ind apart disj wy hz lx iu iv n m

end RACatalog.S0N2.RA79.IndependentCut
