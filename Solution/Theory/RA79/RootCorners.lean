/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Solution.Theory.RA79.RootRay

/-! # Red edges between opposite extremes of the signed neighbourhoods -/

@[expose] public section
namespace RACatalog.S0N2.RA79
open Deletion IntervalContacts
namespace IntervalEdge

variable {X : Type*} {M : code.Rep X} {x t : X} {d b : ℕ}

/-- A point without a red tail has nonred contacts beyond any two
specified points, avoiding all the gaps in the signed order. -/
private theorem beyondPair (f : (Gaps M x).Finite) (r : Red d) (k : Blue b)
    (n : ¬ Tail M x d t b) {p q : X} (i : M.L x p = d) (j : M.L x q = d) :
    ∃ w, M.L x w = d ∧ M.L p w = b ∧ M.L q w = b ∧ w ∉ Gaps M x ∧ ¬ Red (M.L t w) := by
  classical
  obtain ⟨s,l,h⟩ := extreme M r k x (insert p (insert q f.toFinset))
  have hi : Extreme M f.toFinset b s :=
    fun _ m ↦ h _ (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem m))
  unfold Tail at n
  push Not at n
  obtain ⟨w,m,sw,tw⟩ := n s l
  have ps := (h p (by simp)).resolve_left (comparable M r i l)
  have qs := (h q (by simp)).resolve_left (comparable M r j l)
  exact ⟨w,m,step M k ps sw (comparable M r i m),step M k qs sw (comparable M r j m),
    beyondAvoids f k hi sw,tw⟩

/-- For either orientation there is a red edge from an arbitrarily high
point of the first order to an arbitrarily low point of the other. -/
theorem oppositeCorners (f : (Gaps M x).Finite) (r : Red d) (k : Blue b) (F : Finset X) :
    ∃ a z, M.L x a = d ∧ M.L x z = 3 - d ∧ M.L a z = d ∧
      Extreme M F b a ∧ Extreme M F (7 - b) z := by
  classical
  obtain ⟨t,i,n⟩ := escapeTail M x (rr r) k
  rw [rd r] at i
  obtain ⟨a,j,h⟩ := extreme M r k x (insert t (F ∪ f.toFinset))
  have hi : Extreme M f.toFinset b a :=
    fun _ m ↦ h _ (Finset.mem_insert_of_mem (Finset.mem_union_right _ m))
  have ta := (h t (by simp)).resolve_left (comparable M r i j)
  have j' := j.trans (rd r).symm
  have o := oppositeOutside (rr r) j'
  obtain ⟨q,l,aq⟩ := bracket M (rr r) k o.1
  obtain ⟨p,m,pa⟩ := redPath M (rr r) o.1 o.2
  obtain ⟨w,g,pw,qw,fw,tw⟩ := beyondPair f (rr r) k n m l
  -- A red edge from a to w would put w below q by switching at w.
  have aw : ¬ Red (M.L a w) := by
    intro e
    have back := switchAt (convexOfNotMem r g fw)
      (convexOfNotMem r l (beyondAvoids f k hi aq)) r (br k) g j (reverseRed M e)
      ⟨t,i,flip M k ta,fun z ↦ tw (reverseRed M z)⟩ l (flip M k aq)
    unfold Blue at k
    omega
  have low := tailOf (rr r) (br k) o (convexOfNotMem (rr r) j' (extremeAvoids f k hi))
    m (reverseRed M (pa.symm ▸ rr r)) g (flip M k pw) aw
  obtain ⟨z,u,lo,az⟩ := farContact (rr r) (br k) low F
  exact ⟨a,z,j,u,(cyc r j (u.symm ▸ rr r) az).2,
    fun _ v ↦ h _ (Finset.mem_insert_of_mem (Finset.mem_union_left _ v)),lo⟩

end IntervalEdge
end RACatalog.S0N2.RA79
