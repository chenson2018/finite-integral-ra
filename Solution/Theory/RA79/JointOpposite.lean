/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Solution.Theory.RA79.JointPath

/-!
# Opposite singleton types cannot both occur

When neither iteration has cofinally many centres with both signs,
all recurrent upper points together use at most one low returning sign.
-/

@[expose] public section
namespace RACatalog.S0N2.RA79.IndependentCut
open Deletion
variable {X : Type*} {M : code.Rep X} {b d : ℕ} {L H W : X → Prop} {x y z i j p : X}
  (k : Blue b) (cov : ∀ x, L x ∨ H x ∨ W x)
  (cut : ∀ x y, H x → L y → M.L x y ≠ b) (ind : Independent M W)
  (apart : ∀ q, L q → ¬ W q) (disj : ∀ q, H q → ¬ W q)
  (wy : W y) (hz : H z) (lx : L x)
  (few : ¬ OftenBetween M L W b (Both M L W b))
  (revFew : ¬ OftenBetween M H W (7 - b) (Both M H W (7 - b)))

def Single (M : code.Rep X) (H W : X → Prop) (b d : ℕ) (i : X) :=
  H i ∧ Repeat M W b i i ∧ Returns M H W (7 - b) d i ∧ ¬ Both M H W (7 - b) i

theorem Single.eq (r : Red d) (a : Single M H W b d i) {e : ℕ} (s : Red e)
    (h : Returns M H W (7 - b) e i) : e = d := by
  by_contra n
  apply a.2.2.2
  intro f g
  have l : f = e ∨ f = d := by unfold Red at *; omega
  rcases l with rfl|rfl
  · exact h
  exact a.2.2.1

include k cov cut ind apart disj wy hz lx

include few in
theorem transferContact (r : Red d) (a : H i) (rep : Repeat M W b i i)
    (ret : Returns M H W (7 - b) d i) :
    ∃ p, Single M L W (7 - b) (3 - d) p ∧ M.L i p = d := by
  classical
  have swap (u) : H u ∨ L u ∨ W u := by have := cov u; tauto
  have rc (s t) (l : L s) (h : H t) (e : M.L s t = 7 - b) :=
    cut t s h l ((flip M (br k) e).trans (bd k))
  have together : Together M W b {i} := by
    intro G
    obtain ⟨w,ww,hi,iw,_⟩ := rep G
    exact ⟨w,ww,hi,by simpa using iw⟩
  obtain ⟨p,g,n,m,_⟩ := jointSigns k cov cut ind apart disj wy hz lx few
    (Finset.singleton_nonempty i) (by simpa using a) together (rr r) ∅
  have pi := m i (by simp)
  have ip := (rev (rr r) pi).trans (rd r)
  have lo := upperIff (br k) swap rc ind disj apart wy lx a g.1
    (show Red (M.L i p) from ip.symm ▸ r)
  have hi := (upperIff k cov cut ind apart disj wy hz g.1 a
    (show Red (M.L p i) from pi.symm ▸ rr r)).mp rep
  rw [ip] at lo
  rw [pi] at hi
  exact ⟨p,⟨g.1,lo.mpr ret,by rw [bd k]; exact hi,by rw [bd k]; exact n⟩,ip⟩

include few in
theorem transferSign (r : Red d) (a : H i) (rep : Repeat M W b i i)
    (ret : Returns M H W (7 - b) d i) :
    ∃ p, Single M L W (7 - b) (3 - d) p := by
  obtain ⟨p,m,_⟩ := transferContact k cov cut ind apart disj wy hz lx few r a rep ret
  exact ⟨p,m⟩

include revFew in
/-- On a path through a nonrecurrent p, keep v fixed and put the
other neighbour q above a late separator point above i. If q recurs,
its returning signs exclude the type of j unless it has both signs.
The path test then forces v to represent the type of j. -/
theorem fixedEndpoint {v : X} (r : Red d) (a : Single M H W b d i)
    (c : Single M L W (7 - b) d j) (lp : L p) (no : ¬ Repeat M W (7 - b) p p)
    {e : ℕ} (s : Red e) (miss : ¬ Returns M L W b e p)
    (l : L v) (vp : M.L v p = e) :
    LowSigns M L W (7 - b) j = LowSigns M L W (7 - b) v := by
  classical
  have swap (u) : H u ∨ L u ∨ W u := by have := cov u; tauto
  have rc (s t) (l : L s) (h : H t) (e : M.L s t = 7 - b) :=
    cut t s h l ((flip M (br k) e).trans (bd k))
  obtain ⟨t,wt,rule⟩ := missingAbove k cov cut ind apart disj wy hz lp s miss
  obtain ⟨w,ww,top,iw,_⟩ := a.2.1 {t}
  obtain ⟨q,pq,wq⟩ := bracket M s k (show p ≠ w from fun g ↦ apart _ lp (g.symm ▸ ww))
  have lq := rule w ww ((top _ (by simp)).resolve_left (ind _ _ wt ww)) q pq wq
  obtain ⟨u,h,rep,_,eq⟩ := pathTypes (br k) swap rc ind disj apart wy lx hz revFew
    c.1 c.2.1 l lp lq s vp pq
  rcases h with g|g|g
  · rwa [g] at eq
  · exact (no (g ▸ rep)).elim
  subst u
  have iq : Red (M.L i q) := by_contra fun n ↦ cut _ _ a.1 lq (step M k iw wq n)
  have name := a.eq r iq ((upperIff (br k) swap rc ind disj apart wy lx a.1 lq iq).mp rep)
  have ret := (upperIff k cov cut ind apart disj wy hz lq a.1 (reverseRed M iq)).mp a.2.1
  rw [rev r name] at ret
  have mem : 3 - d ∈ LowSigns M L W (7 - b) j := by
    rw [eq]
    exact ⟨rr r,by rw [bd k]; exact ret⟩
  have wrong := c.eq r (rr r) mem.2
  unfold Red at r
  omega

include few revFew in
theorem noTwoSingles (a : Single M H W b 1 i) (c : Single M H W b 2 j) : False := by
  have swap (u) : H u ∨ L u ∨ W u := by have := cov u; tauto
  have rc (s t) (l : L s) (h : H t) (e : M.L s t = 7 - b) :=
    cut t s h l ((flip M (br k) e).trans (bd k))
  obtain ⟨u,mu⟩ := transferSign k cov cut ind apart disj wy hz lx few
    (.inr rfl) c.1 c.2.1 c.2.2.1
  obtain ⟨t,mt⟩ := transferSign k cov cut ind apart disj wy hz lx few
    (.inl rfl) a.1 a.2.1 a.2.2.1
  obtain ⟨G,n⟩ := not_forall.mp few
  obtain ⟨p,between,_,no⟩ := otherEnd (br k) swap rc ind disj apart wy lx hz revFew
    mu.1 mu.2.1 (.inl rfl) mu.2.2.1 mu.2.2.2 G
  rw [bd k] at between
  have bad : ¬ Both M L W b p := fun h ↦ n ⟨p,between,h⟩
  obtain ⟨w,ww,pw⟩ := between.2.2
  have pick : ∃ e, Red e ∧ ¬ Returns M L W b e p := by
    by_contra! r
    exact bad r
  obtain ⟨e,r,miss⟩ := pick
  obtain ⟨v,l,pv⟩ := bothAtExit M k cov cut ind between.1 ww pw (rr r)
  have vp := (rev (rr r) pv).trans (rd r)
  have first := fixedEndpoint k cov cut ind apart disj wy hz lx revFew
    (.inl rfl) a mu between.1 no r miss l vp
  have second := fixedEndpoint k cov cut ind apart disj wy hz lx revFew
    (.inr rfl) c mt between.1 no r miss l vp
  have h : 1 ∈ LowSigns M L W (7 - b) t := by
    rw [second,← first]
    exact ⟨.inl rfl,mu.2.2.1⟩
  exact absurd (mt.eq (.inr rfl) (.inl rfl) h.2) (by decide)


include few revFew in
/-- Every recurrent upper point has the same missing low sign.
The analogous lower statement follows by reversing blue. -/
theorem commonMissing :
    ∃ d, Red d ∧ ∀ i, H i → Repeat M W b i i → ¬ Returns M H W (7 - b) d i := by
  have swap (u) : H u ∨ L u ∨ W u := by have := cov u; tauto
  have rc (s t) (l : L s) (h : H t) (e : M.L s t = 7 - b) :=
    cut t s h l ((flip M (br k) e).trans (bd k))
  by_contra! all
  obtain ⟨i,a,g,t⟩ := all 1 (.inl rfl)
  obtain ⟨j,c,h,u⟩ := all 2 (.inr rfl)
  obtain ⟨p,m⟩ := transferSign k cov cut ind apart disj wy hz lx few (.inl rfl) a g t
  obtain ⟨q,n⟩ := transferSign k cov cut ind apart disj wy hz lx few (.inr rfl) c h u
  exact noTwoSingles (br k) swap rc ind disj apart wy lx hz revFew (by rw [bd k]; exact few) n m

end RACatalog.S0N2.RA79.IndependentCut
