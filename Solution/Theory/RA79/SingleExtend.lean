/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Solution.Theory.RA79.FullOutside

/-! # Extending a signed block by a lower point -/

@[expose] public section
namespace RACatalog.S0N2.RA79.IndependentCut
open Deletion Filter
variable {X : Type*} {M : code.Rep X} {b d : ℕ} {L H W : X → Prop} {x y z i j p : X}
  (k : Blue b) (cov : ∀ x, L x ∨ H x ∨ W x)
  (cut : ∀ x y, H x → L y → M.L x y ≠ b) (ind : Independent M W)
  (apart : ∀ q, L q → ¬ W q) (disj : ∀ q, H q → ¬ W q)
  (wy : W y) (hz : H z) (lx : L x)

variable {A : X → Prop}

include k cov cut ind apart disj wy hz lx

variable (six : ExactPalette M 6)
include six

/-- Turning at a lower contact of a singleton gives a block containing that
contact and excluding all its recurrent upper neighbours. -/
theorem singleExtend (r : Red d) (a : SignedCover M L H W b d A)
    (lp : Outside M L W (7 - b) p) (np : ¬ Both M L W b p)
    (s : Single M H W b d i) (ip : M.L i p = 3 - d) :
    Block M (fun x ↦ (H x ∧ A x) ∨ x = p) ∧
      ∀ j, Core M H W b j → Red (M.L j p) → ¬ A j := by
  classical
  have swap (v) : H v ∨ L v ∨ W v := by have := cov v; tauto
  have rc (u v) (e : L u) (c : H v) (o : M.L u v = 7 - b) :=
    cut v u c e ((flip M (br k) o).trans (bd k))
  have pi := (rev (rr r) ip).trans (rd r)
  have ret := (upperIff k cov cut ind apart disj wy hz lp.1 s.1
    (show Red (M.L p i) from pi.symm ▸ r)).mp s.2.1
  rw [pi] at ret
  let J := fun j ↦ Core M H W b j ∧ Red (M.L j p)
  have raw : Samples M L W b (fun v ↦ v = p) J (fun _ ↦ True) := by
    intro F G
    obtain ⟨q,g,_,⟨w,ww,top,wq,pw⟩,hit⟩ :=
      turnSignOver k cov cut ind apart disj wy hz lp.1 r ret np {i} G
    have iq := (rev (rr r) (hit i (by simp) s.1 pi)).trans (rd r)
    have rep := (upperIff (br k) swap rc ind disj apart wy lx s.1 g.1
      (show Red (M.L i q) from iq.symm ▸ r)).mpr (by rw [iq]; exact s.2.2.1)
    have nq := noFullCore (br k) swap rc ind disj apart wy lx hz six
      (show Core M L W (7 - b) q from ⟨g.1,rep⟩)
    rw [bd k] at nq
    refine ⟨w,q,ww,top,g.1,wq,g.2.2,nq,trivial,
      by rintro _ _ rfl; exact pw.symm ▸ r,?_⟩
    rintro j _ ⟨hj,jp⟩
    have t := (upperIff k cov cut ind apart disj wy hz lp.1 hj.1
      (reverseRed M jp)).mp hj.2
    have pj : M.L p j = d := by
      by_contra ne
      exact np (twoReturns (reverseRed M jp) t r ret (Ne.symm ne))
    exact comparable M r pj pw
  obtain ⟨B,c,put,out,_⟩ := activeRaw k cov cut ind apart disj wy hz lx raw
  have g := c.signed r s (out i ⟨⟨s.1,s.2.1⟩,ip.symm ▸ rr r⟩)
  have sub (v) (m : (H v ∧ A v) ∨ v = p) : B v := by
    rcases m with ⟨h,u⟩|rfl
    · exact by_contra fun n ↦ g.unique k cov cut ind apart disj wy lx r a h n u
    exact put _ rfl
  refine ⟨?_,fun j h e ↦ g.unique k cov cut ind apart disj wy lx r a h.1 (out j ⟨h,e⟩)⟩
  intro v m
  obtain ⟨e,re,miss⟩ := c.block v (sub v m)
  exact ⟨e,re,fun u t ↦ miss u (sub u t)⟩

end RACatalog.S0N2.RA79.IndependentCut
