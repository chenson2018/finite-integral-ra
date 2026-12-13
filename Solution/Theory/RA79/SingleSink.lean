/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Solution.Theory.RA79.FullOutside

/-! # Contacts in the missing sign of a singleton -/

@[expose] public section
namespace RACatalog.S0N2.RA79.IndependentCut
open Deletion Filter
variable {X : Type*} {M : code.Rep X} {b d : ℕ} {L H W : X → Prop} {x y z i j p : X}
  (k : Blue b) (cov : ∀ x, L x ∨ H x ∨ W x)
  (cut : ∀ x y, H x → L y → M.L x y ≠ b) (ind : Independent M W)
  (apart : ∀ q, L q → ¬ W q) (disj : ∀ q, H q → ¬ W q)
  (wy : W y) (hz : H z) (lx : L x)

variable {A B : X → Prop} {u v h t : X}

include k cov cut ind apart disj wy hz lx

/-- A contact in the missing sign is nonrecurrent and has no
successor among the nonrecurrent lower points. -/
theorem singleSink (r : Red d) (s : Single M H W b (3 - d) i) (l : L p)
    (ip : M.L i p = d) :
    Outside M L W (7 - b) p ∧ Returns M L W b (3 - d) p ∧
      ∀ v, Outside M L W (7 - b) v → M.L p v ≠ d := by
  classical
  have swap (u) : H u ∨ L u ∨ W u := by have := cov u; tauto
  have rc (u v) (m : L u) (g : H v) (e : M.L u v = 7 - b) :=
    cut v u g m ((flip M (br k) e).trans (bd k))
  have edge : Red (M.L i p) := ip.symm ▸ r
  have out : Outside M L W (7 - b) p := by
    refine ⟨l, fun rep ↦ ?_⟩
    have ret := (upperIff (br k) swap rc ind disj apart wy lx s.1 l edge).mp rep
    rw [ip] at ret
    have := s.eq (rr r) r ret
    unfold Red at r
    omega
  have ret := (upperIff k cov cut ind apart disj wy hz l s.1 (reverseRed M edge)).mp s.2.1
  rw [rev r ip] at ret
  refine ⟨out,ret,fun v hv pv ↦ ?_⟩
  have final (u) (m : Outside M L W (7 - b) u) : FinalRed M W (7 - b) u :=
    by_contra fun e ↦ m.2 ((recurrence (br k) swap rc ind disj apart hz wy lx u).mpr e)
  obtain ⟨a,wa,f⟩ := final p out
  obtain ⟨c,wc,g⟩ := final v hv
  obtain ⟨t,_,it,tail⟩ := s.2.2.1
  obtain ⟨w,iw,top⟩ := extreme M (rr r) (br k) i {a,c,t}
  have ww := (tail w iw ((top t (by simp)).resolve_left (comparable M (rr r) it iw))).1
  have pw := f w ww ((top a (by simp)).resolve_left (ind _ _ wa ww))
  have vw := g w ww ((top c (by simp)).resolve_left (ind _ _ wc ww))
  exact comparable M r pv (cyc r ip (iw.symm ▸ rr r) pw).2 vw

/-- A second nonrecurrent contact rules out two returning signs
at each endpoint. -/
theorem singleSinkContact (r : Red d) (s : Single M H W b (3 - d) i) (l : L p)
    (ip : M.L i p = d) (hv : Outside M H W b v) (pv : Red (M.L p v)) :
    M.L p v = d ∧ ¬ Both M L W b p ∧ ¬ Both M H W (7 - b) v := by
  have swap (u) : H u ∨ L u ∨ W u := by have := cov u; tauto
  have rc (u v) (m : L u) (g : H v) (e : M.L u v = 7 - b) :=
    cut v u g m ((flip M (br k) e).trans (bd k))
  obtain ⟨out,ret,_⟩ := singleSink k cov cut ind apart disj wy hz lx r s l ip
  have miss := mt (upperIff k cov cut ind apart disj wy hz l hv.1 pv).mpr hv.2
  refine ⟨?_,fun both ↦ miss (both _ pv),fun both ↦ out.2 ?_⟩
  · by_contra n
    apply miss
    rw [show M.L p v = 3 - d by unfold Red at pv r; omega]
    exact ret
  exact (upperIff (br k) swap rc ind disj apart wy lx hv.1 l (reverseRed M pv)).mpr
    (both _ (reverseRed M pv))

/-- Turning a recurrent contact gives a successor in the signed block. -/
theorem singleSource (six : ExactPalette M 6) (r : Red d)
    (a : SignedCover M L H W b (3 - d) A) (s : Single M L W (7 - b) d p)
    (hi : H i) (pi : M.L p i = d) : ∃ q, H q ∧ A q ∧ M.L i q = d := by
  have swap (u) : H u ∨ L u ∨ W u := by have := cov u; tauto
  have rc (u v) (m : L u) (g : H v) (e : M.L u v = 7 - b) :=
    cut v u g m ((flip M (br k) e).trans (bd k))
  have t := singleContact (br k) swap rc ind disj apart wy lx hz six r s hi pi
  rw [bd k] at t
  obtain ⟨q,g,iq,hit⟩ := turnSign (br k) swap rc ind disj apart wy lx hi (rr r)
    t.2.2.1 t.2.2.2 {p} ∅
  have qp := hit p (by simp) s.1 (rev r pi)
  have ret := (upperIff (br k) swap rc ind disj apart wy lx g.1 s.1
    (show Red (M.L q p) from qp.symm ▸ rr (rr r))).mp s.2.1
  rw [qp] at ret
  exact ⟨q,g.1,a.inside (rr r) g.1 ret,iq.trans (rd r)⟩

end RACatalog.S0N2.RA79.IndependentCut
