/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Solution.Theory.RA79.JointEmpty

/-! # An independent cut with two sparse sets of centres gives five colours -/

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

def Outside (M : code.Rep X) (H W : X → Prop) (b : ℕ) (i : X) :=
  H i ∧ ¬ Repeat M W b i i

include k cov cut ind apart disj wy hz lx

variable (cross : ∀ i p, Core M H W b i → Core M L W (7 - b) p → ¬ Red (M.L p i))

include cross in
theorem outsideRole (a : Outside M H W b i) :
    ∃ d, Red d ∧ ∀ u, Outside M H W b u ∨ Outside M L W (7 - b) u → M.L i u ≠ d := by
  have swap (u) : H u ∨ L u ∨ W u := by have := cov u; tauto
  have rc (s t) (l : L s) (h : H t) (e : M.L s t = 7 - b) :=
    cut t s h l ((flip M (br k) e).trans (bd k))
  obtain ⟨j,g⟩ := coreExists k cov cut ind apart disj wy hz lx
  obtain ⟨d,r,n⟩ := outsideJoint g.2 i (notJoint a.2)
  have ret : Returns M H W (7 - b) d i := by
    by_contra miss
    obtain ⟨q,_,iq,o⟩ := missingNeighbour k cov cut ind apart disj wy hz lx cross r a.1 miss
    exact n _ (notJoint o) iq
  refine ⟨d,r,fun u h e ↦ ?_⟩
  rcases h with m|m
  · exact n _ (notJoint m.2) e
  exact m.2 ((upperIff (br k) swap rc ind disj apart wy lx a.1 m.1
    (show Red (M.L i u) from e.symm ▸ r)).mpr (by rw [e]; exact ret))

include cross in
/-- With no red edge between the recurrent parts, the two
nonrecurrent parts together form a single block. -/
theorem outsideBlock :
    Block M (fun u ↦ Outside M H W b u ∨ Outside M L W (7 - b) u) := by
  have swap (u) : H u ∨ L u ∨ W u := by have := cov u; tauto
  have rc (s t) (l : L s) (h : H t) (e : M.L s t = 7 - b) :=
    cut t s h l ((flip M (br k) e).trans (bd k))
  intro u m
  rcases m with h|l
  · exact outsideRole k cov cut ind apart disj wy hz lx cross h
  obtain ⟨d,r,n⟩ := outsideRole (br k) swap rc ind disj apart wy lx hz
    (by rw [bd k]; exact fun _ _ p i e ↦ cross _ _ i p (reverseRed M e)) l
  rw [bd k] at n
  exact ⟨d,r,fun v h ↦ n v h.symm⟩

include few revFew in
theorem fourOfEmpty (a : EmptyTypes M H W b) (c : EmptyTypes M L W (7 - b)) :
    Colourable M 4 := by
  classical
  have swap (u) : H u ∨ L u ∨ W u := by have := cov u; tauto
  have rc (s t) (l : L s) (h : H t) (e : M.L s t = 7 - b) :=
    cut t s h l ((flip M (br k) e).trans (bd k))
  have no : ∀ i p, Core M H W b i → Core M L W (7 - b) p → ¬ Red (M.L p i) :=
    fun _ _ ↦ coreCross k cov cut ind apart disj wy lx a
  have hi := coreIndependent k cov cut ind apart disj wy hz lx few a
  have lo := coreIndependent (br k) swap rc ind disj apart wy lx hz revFew c
  let A (u) := Outside M H W b u ∨ Outside M L W (7 - b) u
  have blk : Block M A := outsideBlock k cov cut ind apart disj wy hz lx no
  have rest : Independent M (fun u ↦ ¬ A u ∧ ¬ W u) := by
    have part (u) (n : ¬ A u ∧ ¬ W u) : Core M H W b u ∨ Core M L W (7 - b) u := by
      unfold A Outside at n
      unfold Core
      have := cov u
      tauto
    intro u v g h r
    rcases part u g with m|m <;> rcases part v h with l|l
    · exact hi _ _ m l r
    · exact no _ _ m l (reverseRed M r)
    · exact no _ _ l m r
    exact lo _ _ m l r
  obtain ⟨f,diff⟩ := splitBlock M blk
  let g (u) : Fin 4 := if A u then (f u).castLE (by decide) else if W u then 2 else 3
  have miss : ∀ i : Fin 2, (i.castLE (by decide) : Fin 4) ≠ 2 ∧
      (i.castLE (by decide) : Fin 4) ≠ 3 := by decide
  refine ⟨g,fun u v r ↦ ?_⟩
  by_cases m : A u
  · by_cases n : A v
    · simpa [g,m,n] using diff u v m n r
    by_cases w : W v <;> simp [g,m,n,w,(miss (f u)).1,(miss (f u)).2]
  by_cases n : A v
  · by_cases w : W u <;> simp [g,m,n,w,(miss (f v)).1.symm,(miss (f v)).2.symm]
  by_cases s : W u <;> by_cases t : W v
  · exact (ind u v s t r).elim
  · simp [g,m,n,s,t]
  · simp [g,m,n,s,t]
  exact (rest u v ⟨m,s⟩ ⟨n,t⟩ r).elim

include few revFew in
theorem fiveOfFew : Colourable M 5 := by
  have swap (u) : H u ∨ L u ∨ W u := by have := cov u; tauto
  have rc (s t) (l : L s) (h : H t) (e : M.L s t = 7 - b) :=
    cut t s h l ((flip M (br k) e).trans (bd k))
  by_contra n
  have a : EmptyTypes M H W b := fun _ h _ r e ↦ n
    (fiveOfReturn k cov cut ind apart disj wy hz lx few revFew r h.1 h.2 e)
  have c : EmptyTypes M L W (7 - b) := fun _ h _ r e ↦ n
    (fiveOfReturn (br k) swap rc ind disj apart wy lx hz revFew
      (by rw [bd k]; exact few) r h.1 h.2 e)
  obtain ⟨f,diff⟩ := fourOfEmpty k cov cut ind apart disj wy hz lx few revFew a c
  exact n ⟨fun u ↦ (f u).castSucc,fun u v r e ↦ diff u v r (Fin.castSucc_injective _ e)⟩

end RACatalog.S0N2.RA79.IndependentCut
