/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Solution.Theory.RA79.SingleLink

/-! # Returning signs on cross edges between recurrent vertices -/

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

variable (six : ExactPalette M 6)
include six

/-- An upper singleton cannot point in its returning direction at a
lower point returning in both signs. Force the singleton into a signed
complement and propagate the two returns along a common sample to
the lower endpoint of a link. -/
theorem noFullContact (r : Red d) (s : Single M H W b d i)
    (l : L p) (ip : M.L i p = d) : ¬ Both M L W b p := by
  classical
  intro t
  have swap (u) : H u ∨ L u ∨ W u := by have := cov u; tauto
  have rc (u v) (m : L u) (g : H v) (e : M.L u v = 7 - b) :=
    cut v u g m ((flip M (br k) e).trans (bd k))
  obtain ⟨small,low,_⟩ := smallSides k cov cut ind apart disj wy hz lx six
  obtain ⟨_,A,a,ni,_⟩ := forceSingle k cov cut ind apart disj wy hz lx small low r s l t ip
  obtain ⟨B,c,_,n,e,re,u⟩ := sixNeedsSingle (br k) swap rc ind disj apart wy lx hz six
  have g := c.signed re u n
  obtain ⟨j,h,hj,nj,lh,nh,jh,_⟩ := signedLink k cov cut ind apart disj wy hz lx six r re a g
  obtain ⟨q,m,iq,hit⟩ := a.sample i s.1 ni d r {j} ∅
  have jq := hit j (by simp) hj nj
  have prop (v) (f : Single M H W b d v) (w) (lw : L w) (tw : Both M L W b w)
      (vw : M.L v w = d) (z) (lz : L z) (vz : M.L v z = d) : Both M L W b z := by
    have full : FullTarget M H L W (7 - b) d v := by
      unfold FullTarget
      rw [bd k]
      exact ⟨f,w,lw,tw,vw⟩
    have := full.all (br k) swap rc ind disj apart wy lx hz r lz vz
    rwa [bd k] at this
  have tq := prop i s p l t ip q m.1 iq
  have th := prop j (a.sign j hj nj) q m.1 tq jq h lh jh
  exact (g.sign h lh nh).2.2.2 (by rwa [bd k])

/-- An edge in the returning sign forces the opposite endpoint to
be a singleton with the opposite sign. -/
theorem singleContact (r : Red d) (s : Single M H W b d i)
    (l : L p) (ip : M.L i p = d) : Single M L W (7 - b) (3 - d) p := by
  have swap (u) : H u ∨ L u ∨ W u := by have := cov u; tauto
  have rc (u v) (m : L u) (g : H v) (e : M.L u v = 7 - b) :=
    cut v u g m ((flip M (br k) e).trans (bd k))
  have edge : Red (M.L i p) := ip.symm ▸ r
  have rep := (upperIff (br k) swap rc ind disj apart wy lx s.1 l edge).mpr
    (by rw [ip]; exact s.2.2.1)
  have ret := (upperIff k cov cut ind apart disj wy hz l s.1 (reverseRed M edge)).mp s.2.1
  rw [rev r ip] at ret
  exact ⟨l,rep,by rwa [bd k],
    by rw [bd k]; exact noFullContact k cov cut ind apart disj wy hz lx six r s l ip⟩

end RACatalog.S0N2.RA79.IndependentCut
