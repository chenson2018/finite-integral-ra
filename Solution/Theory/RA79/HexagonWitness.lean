/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Solution.Theory.RA79.HexagonAllowedRules
public import Solution.Theory.RA79.HexagonElimination
public import Solution.Theory.RA79.CheckLabels

/-!
# Applying witness elimination to the normalized six-cycle

The orientation of each colour may have been reversed independently.
The four label indices used in the profile calculation still have
exactly the legal triangles of the catalog algebra in either orientation.
-/

@[expose] public section
namespace RACatalog.S0N2.RA79.PairSamples.Hexagon.Frame
open Deletion
variable {X : Type*} {M : code.Rep X} {b d : ℕ} {F : Frame M b d}

theorem label_table (k : Blue b) (r : Red d) :
    ∀ i j l : Fin 4, code.cyc (label b d i) (label b d j) (label b d l) =
      Checks.legal i j l := by
  rcases k with rfl|rfl <;> rcases r with rfl|rfl <;> decide +kernel

theorem label_range (k : Blue b) (r : Red d) (v : ℕ) (h : Red v ∨ Blue v) :
    ∃ i, v = label b d i := by
  have t : v = d ∨ v = 3 - d ∨ v = b ∨ v = 7 - b := by
    unfold Red Blue at *
    omega
  rcases t with t|t|t|t
  · exact ⟨0,t⟩
  · exact ⟨1,t⟩
  · exact ⟨2,t⟩
  exact ⟨3,t⟩

theorem Has.labelled (k : Blue b) (r : Red d) {x i v} (h : F.Has x i v) :
    ∃ a, v = label b d a := by
  refine label_range k r v (h.colour.imp_right fun e ↦ ?_)
  rw [e]
  have all : ∀ i, Blue (side b i) := by
    rcases k with rfl|rfl <;> decide +kernel
  exact all i

theorem label_witness (k : Blue b) (r : Red d) {x y : X} {i : Fin 4}
    (h : M.L x y = label b d i) (a c : Fin 4) (t : Checks.legal i c a = true) :
    ∃ z, M.L x z = label b d a ∧ M.L y z = label b d c := by
  have bound : ∀ i, label b d i < code.k := by
    rcases k with rfl|rfl <;> rcases r with rfl|rfl <;> decide +kernel
  have conv : ∀ i, code.conv (code.conv (label b d i)) = label b d i := by
    rcases k with rfl|rfl <;> rcases r with rfl|rfl <;> decide +kernel
  have cb : ∀ i, code.conv (label b d i) < code.k := by
    rcases k with rfl|rfl <;> rcases r with rfl|rfl <;> decide +kernel
  rw [← label_table k r] at t
  have u := sound.lawful.cyc_right (bound i) (bound c) (bound a) t
  obtain ⟨z,g,h'⟩ := M.wit x y _ _ (bound a) (cb c) (h.symm ▸ u)
  exact ⟨z,g,by rw [M.L_conv sound.lawful z y,h',conv]⟩

theorem impossible (k : Blue b) (r : Red d)
    (profiles : ∀ x, ∃ t, ∀ i : Fin 5, ∀ a : Fin 4,
      F.Has x (Fin.castLE (by decide) i) (label b d a) ↔ profile t i a) : False := by
  apply noProfiles (fun x i a ↦ F.Has x (Fin.castLE (by decide) i) (label b d a))
    (fun x i y ↦ M.L x y = label b d i) _ (fun _ _ _ h ↦ label_witness k r h) _ _ profiles
  · obtain ⟨x,h⟩ := (read M F.P F.Q).exists
    obtain ⟨y,e⟩ := h.exists
    obtain ⟨i,m⟩ := label_range k r _ (Or.inl (F.pair.hits k).1)
    exact ⟨x,i,y,e.trans m⟩
  · intro x i y h j a p
    obtain ⟨v,q,w⟩ := p.forward y
    obtain ⟨z,rfl⟩ := q.labelled k r
    exact ⟨z,q,by rwa [h,label_table k r] at w⟩
  intro x i y h j c p
  obtain ⟨v,q,w⟩ := p.backward x
  obtain ⟨z,rfl⟩ := q.labelled k r
  exact ⟨z,q,by rwa [h,label_table k r] at w⟩

end RACatalog.S0N2.RA79.PairSamples.Hexagon.Frame
