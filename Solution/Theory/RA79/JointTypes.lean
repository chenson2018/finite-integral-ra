/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Solution.Theory.RA79.JointSigns

/-! # The low returning signs of jointly recurrent upper points -/

@[expose] public section
namespace RACatalog.S0N2.RA79.IndependentCut
open Deletion Filter

variable {X : Type*} {M : code.Rep X} {b d : ℕ} {L H W : X → Prop} {x y z i j : X}
  (k : Blue b) (cov : ∀ x, L x ∨ H x ∨ W x)
  (cut : ∀ x y, H x → L y → M.L x y ≠ b) (ind : Independent M W)
  (apart : ∀ q, L q → ¬ W q) (disj : ∀ q, H q → ¬ W q)
  (wy : W y) (hz : H z) (lx : L x)
  (few : ¬ OftenBetween M L W b (Both M L W b))

/-- Upper points that cannot recur with a given recurrent point
form a block, even if Both is cofinal. -/
theorem outsideJoint (rep : Repeat M W b i i) :
    Block M (fun j ↦ ¬ Repeat M W b i j) := by
  classical
  choose w a hi l r using rep
  apply limitBlock M (f := atTop) w
  intro j n
  unfold Repeat at n
  push Not at n
  obtain ⟨F,m⟩ := n
  filter_upwards [eventually_ge_atTop (insert j F)] with G g
  exact (hi G j (g (by simp))).resolve_right
    (m (w G) (a G) (fun u e ↦ hi G u (g (by simp [e]))) (l G))

def LowSigns (M : code.Rep X) (H W : X → Prop) (b : ℕ) (i : X) : Set ℕ :=
  {d | Red d ∧ Returns M H W (7-b) d i}

include k cov cut ind apart disj wy hz lx few

theorem jointType (a : H i) (c : H j) (rep : Repeat M W b i j) :
    ¬ Red (M.L i j) ∧ LowSigns M H W b i = LowSigns M H W b j := by
  classical
  have swap (u) : H u ∨ L u ∨ W u := by have := cov u; tauto
  have rc (s t) (l : L s) (h : H t) (e : M.L s t = 7-b) :=
    cut t s h l ((flip M (br k) e).trans (bd k))
  refine ⟨fun e ↦ few ?_,?_⟩
  · intro G
    obtain ⟨p,g,m,_⟩ := jointBetween k cov cut ind apart disj wy hz lx a c e rep G
    exact ⟨p,g,m⟩
  have up (u) (h : u ∈ ({i,j} : Finset X)) : H u := by
    simp only [Finset.mem_insert,Finset.mem_singleton] at h
    rcases h with rfl|rfl <;> assumption
  have together : Together M W b {i,j} := by
    intro G
    obtain ⟨w,ww,hi,iw,jw⟩ := rep G
    refine ⟨w,ww,hi,fun u h ↦ ?_⟩
    simp only [Finset.mem_insert,Finset.mem_singleton] at h
    rcases h with rfl|rfl <;> assumption
  ext d
  simp only [LowSigns,Set.mem_ofPred_eq]
  apply and_congr_right
  intro r
  obtain ⟨p,g,_,e,_⟩ := jointSigns k cov cut ind apart disj wy hz lx few
    (Finset.insert_nonempty _ _) up together (rr r) ∅
  have rule (u) (m : u ∈ ({i,j} : Finset X)) :
      Repeat M W (7-b) p p ↔ Returns M H W (7-b) d u := by
    have h := (rev (rr r) (e u m)).trans (rd r)
    have t := upperIff (br k) swap rc ind disj apart wy lx (up u m) g.1
      (show Red (M.L u p) from h.symm ▸ r)
    rwa [h] at t
  exact (rule i (by simp)).symm.trans (rule j (by simp))

/-- Every upper directed red path of length two contains a recurrent
point of the same low type as each specified recurrent upper point. -/
theorem pathTypes (a : H i) (rep : Repeat M W b i i)
    {u v t : X} (hu : H u) (hv : H v) (ht : H t)
    (r : Red d) (uv : M.L u v = d) (vt : M.L v t = d) :
    ∃ j, (j = u ∨ j = v ∨ j = t) ∧ Repeat M W b j j ∧
      ¬ Red (M.L i j) ∧ LowSigns M H W b i = LowSigns M H W b j := by
  have pick : Repeat M W b i u ∨ Repeat M W b i v ∨ Repeat M W b i t := by
    by_contra! n
    obtain ⟨e,s,miss⟩ := outsideJoint rep v n.2.1
    have g := miss u n.1
    have h := miss t n.2.2
    have := rev r uv
    unfold Red at r s
    omega
  have done (j) (m : j = u ∨ j = v ∨ j = t) (h : H j) (p : Repeat M W b i j) :
      ∃ j, (j = u ∨ j = v ∨ j = t) ∧ Repeat M W b j j ∧
        ¬ Red (M.L i j) ∧ LowSigns M H W b i = LowSigns M H W b j := by
    refine ⟨j,m,fun G ↦ ?_,jointType k cov cut ind apart disj wy hz lx few a h p⟩
    obtain ⟨w,g,l,_,e⟩ := p G
    exact ⟨w,g,l,e,e⟩
  rcases pick with p|p|p
  · exact done u (.inl rfl) hu p
  · exact done v (.inr (.inl rfl)) hv p
  exact done t (.inr (.inr rfl)) ht p

theorem threeTypes :
    ∃ E : Finset X, E.card ≤ 3 ∧ ∀ i, H i → Repeat M W b i i →
      ∃ j ∈ E, H j ∧ Repeat M W b j j ∧ ¬ Red (M.L i j) ∧
        LowSigns M H W b i = LowSigns M H W b j := by
  classical
  have swap (u) : H u ∨ L u ∨ W u := by have := cov u; tauto
  have rc (s t) (l : L s) (h : H t) (e : M.L s t = 7-b) :=
    cut t s h l ((flip M (br k) e).trans (bd k))
  obtain ⟨v,_,hv,_,m⟩ := manyExits M (br k) swap rc ind hz wy (fun e ↦ disj z hz (e ▸ wy)) ∅
  obtain ⟨u,hu,vu⟩ := m 2 (.inr rfl)
  obtain ⟨t,ht,vt⟩ := m 1 (.inl rfl)
  refine ⟨{u,v,t},?_,fun i hi rep ↦ ?_⟩
  · exact (Finset.card_insert_le _ _).trans (Nat.succ_le_succ
      ((Finset.card_insert_le _ _).trans (by simp)))
  obtain ⟨j,e,g,h,l⟩ := pathTypes k cov cut ind apart disj wy hz lx few hi rep hu hv ht
    (.inl rfl) (rev (.inr rfl) vu) vt
  refine ⟨j,by simpa using e,?_,g,h,l⟩
  rcases e with rfl|rfl|rfl <;> assumption

end RACatalog.S0N2.RA79.IndependentCut
