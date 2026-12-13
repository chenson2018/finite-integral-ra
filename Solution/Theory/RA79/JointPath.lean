/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Solution.Theory.RA79.JointTypes

/-! # A nonrecurrent neighbour at the opposite end -/

@[expose] public section
namespace RACatalog.S0N2.RA79.IndependentCut
open Deletion
variable {X : Type*} {M : code.Rep X} {b d : ℕ} {L H W : X → Prop} {x y z i j : X}
  (k : Blue b) (cov : ∀ x, L x ∨ H x ∨ W x)
  (cut : ∀ x y, H x → L y → M.L x y ≠ b) (ind : Independent M W)
  (apart : ∀ q, L q → ¬ W q) (disj : ∀ q, H q → ¬ W q)
  (wy : W y) (hz : H z) (lx : L x)
  (few : ¬ OftenBetween M L W b (Both M L W b))

include k cov cut ind apart disj wy hz lx few

/-- A high recurrent point with exactly one low return has neighbours
of the other sign, arbitrarily far into the low iteration. None of
the neighbours produced here is high recurrent. -/
theorem otherEndVia (a : H i) (rep : Repeat M W b i i) (r : Red d)
    (ret : Returns M H W (7 - b) d i) (no : ¬ Both M H W (7 - b) i) :
    OftenBetween M H W (7 - b) fun q ↦ M.L i q = 3 - d ∧ ¬ Repeat M W b q q ∧
      ∃ w, W w ∧ M.L q w = b ∧ M.L i w = d := by
  classical
  have swap (u) : H u ∨ L u ∨ W u := by have := cov u; tauto
  have rc (s t) (l : L s) (h : H t) (e : M.L s t = 7-b) :=
    cut t s h l ((flip M (br k) e).trans (bd k))
  have together : Together M W b {i} := by
    intro G
    obtain ⟨w,ww,hi,iw,_⟩ := rep G
    exact ⟨w,ww,hi,by simpa using iw⟩
  obtain ⟨p,g,n,m,_⟩ := jointSigns k cov cut ind apart disj wy hz lx few
    (Finset.singleton_nonempty i) (by simpa using a) together (rr r) ∅
  have pi := m i (by simp)
  have ip := (rev (rr r) pi).trans (rd r)
  have t := (upperIff k cov cut ind apart disj wy hz g.1 a (pi.symm ▸ rr r)).mp rep
  intro G
  obtain ⟨q,u,iq,⟨w,ww,wq,iw⟩,h⟩ := turnSignVia (br k) swap rc ind disj apart wy lx a r ret no {p} G
  have pq := (rev (rr r) (h p (by simp) g.1 ip)).trans (rd r)
  refine ⟨q,u,iq,(fun e ↦ n ?_),w,ww,(flip M (br k) wq).trans (bd k),iw⟩
  have s := (upperIff k cov cut ind apart disj wy hz g.1 u.1 (pq.symm ▸ r)).mp e
  intro d' r'
  have eq : d' = M.L p i ∨ d' = M.L p q := by unfold Red at *; omega
  rcases eq with rfl|rfl
  · exact t
  exact s

theorem otherEnd (a : H i) (rep : Repeat M W b i i) (r : Red d)
    (ret : Returns M H W (7 - b) d i) (no : ¬ Both M H W (7 - b) i) :
    OftenBetween M H W (7 - b) fun q ↦ M.L i q = 3 - d ∧ ¬ Repeat M W b q q := by
  intro G
  obtain ⟨q,m,e,h,_⟩ := otherEndVia k cov cut ind apart disj wy hz lx few a rep r ret no G
  exact ⟨q,m,e,h⟩

/-- Two representatives suffice if a recurrent point with one low
return has an upper neighbour in that sign. -/
theorem twoTypesAt (a : H i) (rep : Repeat M W b i i) (r : Red d)
    (ret : Returns M H W (7 - b) d i) (no : ¬ Both M H W (7 - b) i)
    (c : H j) (ij : M.L i j = d) :
    ∀ v, H v → Repeat M W b v v → LowSigns M H W b v = LowSigns M H W b i ∨
      LowSigns M H W b v = LowSigns M H W b j := by
  obtain ⟨q,u,iq,n⟩ := otherEnd k cov cut ind apart disj wy hz lx few a rep r ret no ∅
  intro v h t
  obtain ⟨s,e,g,_,eq⟩ := pathTypes k cov cut ind apart disj wy hz lx few h t u.1 a c r
    ((rev (rr r) iq).trans (rd r)) ij
  rcases e with rfl|rfl|rfl
  · exact (n g).elim
  · exact .inl eq
  exact .inr eq

/-- Two types suffice without any assumption on upper cycles. -/
theorem twoTypes :
    ∃ S T : Set ℕ, ∀ v, H v → Repeat M W b v v →
      LowSigns M H W b v = S ∨ LowSigns M H W b v = T := by
  by_cases h : ∃ i, H i ∧ Repeat M W b i i ∧ ¬ Both M H W (7 - b) i ∧
      ∃ d, Red d ∧ Returns M H W (7 - b) d i
  · obtain ⟨i,m,rep,no,d,r,t⟩ := h
    obtain ⟨q,⟨hq,_,v,wv,qv⟩,_,n⟩ := otherEnd k cov cut ind apart disj wy hz lx few
      m rep r t no ∅
    have swap (u) : H u ∨ L u ∨ W u := by have := cov u; tauto
    have rc (s t) (l : L s) (h : H t) (e : M.L s t = 7 - b) :=
      cut t s h l ((flip M (br k) e).trans (bd k))
    obtain ⟨u,hu,qu⟩ := bothAtExit M (br k) swap rc ind hq wv qv (.inr rfl)
    obtain ⟨z,hz',qz⟩ := bothAtExit M (br k) swap rc ind hq wv qv (.inl rfl)
    refine ⟨LowSigns M H W b u,LowSigns M H W b z,fun j a g ↦ ?_⟩
    obtain ⟨l,p,big,_,eq⟩ := pathTypes k cov cut ind apart disj wy hz lx few a g hu hq hz'
      (.inl rfl) (rev (.inr rfl) qu) qz
    rcases p with rfl|rfl|rfl
    · exact .inl eq
    · exact (n big).elim
    exact .inr eq
  refine ⟨∅,{d | Red d},fun i m g ↦ ?_⟩
  by_cases a : Both M H W (7 - b) i
  · exact .inr (Set.ext fun d ↦ ⟨fun n ↦ n.1,fun r ↦ ⟨r,a d r⟩⟩)
  exact .inl (Set.eq_empty_of_forall_notMem fun d n ↦ h ⟨i,m,g,a,d,n⟩)

end RACatalog.S0N2.RA79.IndependentCut
