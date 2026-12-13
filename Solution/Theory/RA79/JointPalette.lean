/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Solution.Theory.RA79.JointFilter
public import Solution.Theory.RA79.Chromatic

/-! # Five colours from a nonempty recurring type -/

@[expose] public section
namespace RACatalog.S0N2.RA79.IndependentCut
open Deletion Filter
variable {X : Type*} {M : code.Rep X} {b d : ℕ} {L H W : X → Prop} {x y z i j p : X}
  (k : Blue b) (cov : ∀ x, L x ∨ H x ∨ W x)
  (cut : ∀ x y, H x → L y → M.L x y ≠ b) (ind : Independent M W)
  (apart : ∀ q, L q → ¬ W q) (disj : ∀ q, H q → ¬ W q)
  (wy : W y) (hz : H z) (lx : L x)
  (few : ¬ OftenBetween M L W b (Both M L W b))
  (revFew : ¬ OftenBetween M H W (7 - b) (Both M H W (7 - b)))

def Rest (M : code.Rep X) (H W : X → Prop) (b d : ℕ) (u : X) :=
  H u ∧ ¬ Single M H W b d u

include k cov cut ind apart disj wy hz lx few revFew

theorem toSingle (_r : Red d) (a : H i) (rep : Repeat M W b i i)
    (ret : Returns M H W (7 - b) d i) : Single M H W b d i := by
  obtain ⟨e,s,n⟩ := commonMissing k cov cut ind apart disj wy hz lx few revFew
  exact ⟨a,rep,ret,fun h ↦ n i a rep (h e s)⟩

/-- Each lower singleton can be added separately to the remaining
upper points. Sample its returning red neighbourhood towards the high end. -/
theorem addSingle (r : Red d) (l : Single M L W (7 - b) (3 - d) p) :
    Block M (fun u ↦ Rest M H W b d u ∨ u = p) := by
  classical
  have swap (u) : H u ∨ L u ∨ W u := by have := cov u; tauto
  have rc (s t) (l : L s) (h : H t) (e : M.L s t = 7 - b) :=
    cut t s h l ((flip M (br k) e).trans (bd k))
  obtain ⟨j,g,pj⟩ := transferContact (br k) swap rc ind disj apart wy lx hz revFew
    (rr r) l.1 l.2.1 l.2.2.1
  rw [bd k,rd r] at g
  have ret := l.2.2.1
  rw [bd k] at ret
  obtain ⟨t,_,pt,tail⟩ := ret
  choose w lab top using fun G : Finset X ↦ extreme M (rr r) k p (insert t (insert j G))
  apply limitBlock M (f := atTop) w
  intro u m
  rcases m with ⟨h,n⟩|rfl
  · have no : ¬ Repeat M W b j u :=
      fun e ↦ n (sameSingle k cov cut ind apart disj wy hz lx few r g h e)
    unfold Repeat at no
    push Not at no
    obtain ⟨F,f⟩ := no
    filter_upwards [eventually_ge_atTop (insert u F)] with G sub
    have ww := (tail _ (lab G)
      ((top G t (by simp)).resolve_left (comparable M (rr r) pt (lab G)))).1
    have jw := (top G j (by simp)).resolve_left (comparable M (rr r) pj (lab G))
    exact (top G u (by simp [sub (Finset.mem_insert_self u F)])).resolve_right
      (f _ ww (fun v m ↦ top G v (by simp [sub (Finset.mem_insert_of_mem m)])) jw)
  exact Eventually.of_forall fun G ↦ (lab G).symm ▸ rr r

theorem restMiss (r : Red d) (h : Rest M H W b d i)
    (l : Single M L W (7 - b) (3 - d) p) : M.L i p ≠ d := by
  have swap (u) : H u ∨ L u ∨ W u := by have := cov u; tauto
  have rc (s t) (l : L s) (h : H t) (e : M.L s t = 7 - b) :=
    cut t s h l ((flip M (br k) e).trans (bd k))
  intro e
  have a := upperIff k cov cut ind apart disj wy hz l.1 h.1
    (show Red (M.L p i) from (rev r e).symm ▸ rr r)
  have u := (upperIff (br k) swap rc ind disj apart wy lx h.1 l.1
    (show Red (M.L i p) from e.symm ▸ r)).mp l.2.1
  rw [e] at u
  rw [rev r e] at a
  exact h.2 (toSingle k cov cut ind apart disj wy hz lx few revFew r h.1
    (a.mpr (by rw [← bd k]; exact l.2.2.1)) u)

theorem mixedBlock (r : Red d) (a : Single M H W b d i) :
    Block M (fun u ↦ Rest M H W b d u ∨ Single M L W (7 - b) (3 - d) u) := by
  have swap (u) : H u ∨ L u ∨ W u := by have := cov u; tauto
  have rc (s t) (l : L s) (h : H t) (e : M.L s t = 7 - b) :=
    cut t s h l ((flip M (br k) e).trans (bd k))
  have miss := fun {i p} ↦ restMiss k cov cut ind apart disj wy hz lx few revFew
    (i := i) (p := p) r
  intro u m
  rcases m with h|l
  · by_cases n : ∃ p, Single M L W (7 - b) (3 - d) p ∧ M.L u p = 3 - d
    · obtain ⟨p,g,e⟩ := n
      obtain ⟨s,v,no⟩ := addSingle k cov cut ind apart disj wy hz lx few revFew r g u (.inl h)
      have ne : 3 - d ≠ s := fun b ↦ no p (.inr rfl) (e.trans b)
      have eq : s = d := by unfold Red at *; omega
      subst s
      exact ⟨d,r,fun t z ↦ z.elim (fun c ↦ no t (.inl c)) (miss h)⟩
    obtain ⟨s,v,no⟩ := outsideJoint a.2.1 u
      (fun e ↦ h.2 (sameSingle k cov cut ind apart disj wy hz lx few r a h.1 e))
    refine ⟨s,v,fun t z ↦ ?_⟩
    rcases z with c|f
    · exact no t (fun e ↦ c.2 (sameSingle k cov cut ind apart disj wy hz lx few r a c.1 e))
    intro e
    have := miss h f
    exact n ⟨t,f,by unfold Red at r v; omega⟩
  refine ⟨3 - d,rr r,fun t v e ↦ ?_⟩
  rcases v with h|g
  · exact miss h l ((rev (rr r) e).trans (rd r))
  exact singleIndependent (br k) swap rc ind disj apart wy lx hz revFew (rr r) u t l g
    (e.symm ▸ rr r)

theorem fiveOfReturn (r : Red d) (a : H i) (rep : Repeat M W b i i)
    (ret : Returns M H W (7 - b) d i) : Colourable M 5 := by
  have swap (u) : H u ∨ L u ∨ W u := by have := cov u; tauto
  have rc (s t) (l : L s) (h : H t) (e : M.L s t = 7 - b) :=
    cut t s h l ((flip M (br k) e).trans (bd k))
  have s := toSingle k cov cut ind apart disj wy hz lx few revFew r a rep ret
  obtain ⟨p,l⟩ := transferSign k cov cut ind apart disj wy hz lx few r a rep ret
  have first := mixedBlock k cov cut ind apart disj wy hz lx few revFew r s
  have second := mixedBlock (br k) swap rc ind disj apart wy lx hz revFew
    (by rw [bd k]; exact few) (rr r) l
  rw [bd k,rd r] at second
  obtain ⟨f,h⟩ := palette M first second (fun _ ↦ (0 : Fin 1))
  refine ⟨f,fun u v e eq ↦ ?_⟩
  obtain ⟨m,n,c,g,_⟩ := h u v e eq
  unfold Rest at *
  exact ind u v (by have := cov u; tauto) (by have := cov v; tauto) e

end RACatalog.S0N2.RA79.IndependentCut
