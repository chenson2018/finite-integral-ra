/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Solution.Theory.RA79.IsolatedMarks

/-!
# Signed targets at a generic point

The target can depend on the ordinary sample. A separator detects the
class of its marginal. When a second sample is coupled to the first,
retaining the actual target gives both joint comparisons and a constraint
on their labels.
-/

@[expose] public section
namespace RACatalog.S0N2.RA79.PairSamples.CrossingGraph
open Filter Deletion
variable {X : Type*} {M : code.Rep X} {b c d f : ℕ}
  {H L P Q S U : Ultrafilter X} {i : Vertex M b} {j : Vertex M (7 - b)}

def Supports (M : code.Rep X) (P : Ultrafilter X) (i : Vertex M b) (d : ℕ) :=
  ∀ᶠ x in P, ∃ U ∈ probes i, first M (pure x) U = d

namespace Supports

theorem of_hit (u : U ∈ probes i) (e : first M P U = d) : Supports M P i d :=
  (read M P U).mono fun _ t ↦ ⟨U,u,(firstPureOfEventually t).trans e⟩

theorem pure_iff {x : X} : Supports M (pure x) i d ↔
    ∃ U ∈ probes i, first M (pure x) U = d := Iff.rfl

theorem pair (r : Red d) (u : Supports M P i d) (v : Supports M P i (3 - d)) :
    ∀ᶠ x in P, Both (pure x) i := by
  apply (u.and v).mono
  rintro x ⟨a,g⟩ e t
  have n : e = d ∨ e = 3 - d := by unfold Red at r t; omega
  rcases n with rfl|rfl
  · exact a
  exact g

private theorem moving {D : Ultrafilter (X × X)} (V : X → Ultrafilter X)
    (z : X × X → X) (m : ∀ᶠ p in D, first M (pure (z p)) (V p.1) = d) :
    Joint M (D.map z) ((D.map Prod.fst).bind V) d := by
  let R := D.bind fun p ↦ (V p.1).map fun t ↦ (z p,t)
  refine ⟨R,?_,?_,?_⟩
  · apply Ultrafilter.ext
    intro s
    change (∀ᶠ p in D, ∀ᶠ _ : X in V p.1, z p ∈ s) ↔ ∀ᶠ p in D, z p ∈ s
    simp
  · rfl
  change ∀ᶠ p in D, ∀ᶠ t in V p.1, M.L (z p) t = d
  apply m.mono
  intro p e
  rw [← e]
  exact read M (pure (z p)) (V p.1)

/-- Retain the chosen target after fixing a joint comparison. Either endpoint
may use the return-sign rule at any bounded middle. -/
theorem retain (u : Supports M P i d)
    (detect : ∀ U, AtEnd M b U → (U ∈ probes i ↔ first M U S = b))
    (g : Joint M P Q c) :
    ∃ U ∈ probes i, Joint M P U d ∧
      (∀ T, Blue b → Window M T b → Red d → first M P T = d → first M U T = 7 - b) ∧
      ∃ f, Joint M Q U f ∧ (Red f ∨ f = b) ∧ code.cyc c f d = true ∧
      ∀ T, Blue b → Window M T b → Red f → first M Q T = f → first M U T = 7 - b := by
  classical
  have chooseTarget (x : X) : ∃ U : Ultrafilter X,
      (∃ T ∈ probes i, first M (pure x) T = d) → U ∈ probes i ∧ first M (pure x) U = d := by
    by_cases t : ∃ T ∈ probes i, first M (pure x) T = d
    · obtain ⟨T,p,q⟩ := t
      exact ⟨T,fun _ ↦ ⟨p,q⟩⟩
    exact ⟨P,fun h ↦ (t h).elim⟩
  choose V v using chooseTarget
  have chosen : ∀ᶠ x in P, V x ∈ probes i ∧ first M (pure x) (V x) = d :=
    u.mono fun x e ↦ v x e
  have far : AtEnd M b (P.bind V) := fun F ↦ chosen.mono fun _ t ↦ t.1.1 F
  have mem : P.bind V ∈ probes i := by
    obtain ⟨x,e,w⟩ := (chosen.and (firstBind M P V S)).exists
    exact (detect _ far).mpr (w.symm.trans ((detect _ e.1.1).mp e.1))
  obtain ⟨D,rfl,rfl,t⟩ := g
  have onD := pull chosen
  have pick : ∀ᶠ p : X × X in D, ∃ a : Fin 5, first M (pure p.2) (V p.1) = a.val :=
    Eventually.of_forall fun p : X × X ↦ ⟨⟨_,(choice M (pure p.2) (V p.1)).choose.isLt⟩,rfl⟩
  obtain ⟨a,e⟩ := Ultrafilter.eventually_exists_iff.mp pick
  have mark (z : X × X → X) {f : ℕ} (w : ∀ᶠ p in D, first M (pure (z p)) (V p.1) = f)
      (T) (k : Blue b) (win : Window M T b) (r : Red f) (m : first M (D.map z) T = f) :
      first M ((D.map Prod.fst).bind V) T = 7 - b := by
    obtain ⟨p,v,u,g,h⟩ := (onD.and (w.and ((pull (read M (D.map z) T)).and
      (pull (firstBind M (D.map Prod.fst) V T))))).exists
    exact h.symm.trans (win.mark k r v.1.1 ((firstPureOfEventually g).trans m) u)
  have sign := onD.mono fun _ w ↦ w.2
  refine ⟨_,mem,moving V Prod.fst sign,mark Prod.fst sign,a.val,moving V Prod.snd e,?_,?_,
    mark Prod.snd e⟩
  · obtain ⟨p,_,h,w⟩ := (t.and (onD.and e)).exists
    exact w ▸ h.1.1.colour (pure p.2)
  obtain ⟨p,l,h,w⟩ := (t.and (onD.and e)).exists
  have cyc := triangle M (pure p.1) (pure p.2) (V p.1)
  rw [firstPurePure,l,h.2,w] at cyc
  exact cyc

theorem extend (u : Supports M P i d)
    (detect : ∀ U, AtEnd M b U → (U ∈ probes i ↔ first M U S = b))
    (g : Joint M P Q c) :
    ∃ U ∈ probes i, Joint M P U d ∧
      ∃ f, Joint M Q U f ∧ (Red f ∨ f = b) ∧ code.cyc c f d = true := by
  obtain ⟨U,p,t,_,f,v,e,w,_⟩ := u.retain detect g
  exact ⟨U,p,t,f,v,e,w⟩

theorem avoid (u : Supports M P i d)
    (detect : ∀ U, AtEnd M b U → (U ∈ probes i ↔ first M U S = b))
    (r : Red d) (g : Joint M P Q d) :
    ∃ U ∈ probes i, Joint M P U d ∧ Joint M Q U b := by
  obtain ⟨U,p,t,f,v,e,w⟩ := u.extend detect g
  have eq := e.resolve_left fun z ↦ Rules.neqR r (red_cycle r z r w).2
  exact ⟨U,p,t,eq ▸ v⟩

end Supports

namespace Isolated
variable [Nonempty X] (a : Isolated i j) (k : Blue b)
include a k

theorem support_low (h : H ∈ probes i) (r : Red d) : Supports M H j d :=
  (a.generic_low k h).mono fun _ g ↦ g.1 d r

theorem support_high (l : L ∈ probes j) (r : Red d) : Supports M L i d :=
  (a.generic_high k l).mono fun _ g ↦ g.1 d r

theorem incompatible (r : Red d) (t : Red f)
    (u : Supports M P i d) (v : Supports M P j f) : False := by
  obtain ⟨_,⟨H,h,e⟩,L,l,g⟩ := (u.and v).exists
  exact a.no_hits k h l (e.symm ▸ r) (g.symm ▸ t)

variable (h : H ∈ probes i) (l : L ∈ probes j) (s : Separates M H L S b)
include h l s

theorem compulsory_high (m : first M P S = 7 - b) :
    ∃ d, Red d ∧ Supports M P i d :=
  ⟨_,a.hits_high k h l s m h,Supports.of_hit h rfl⟩

theorem compulsory_low (m : first M P S = b) :
    ∃ d, Red d ∧ Supports M P j d :=
  ⟨_,a.hits_low k h l s m l,Supports.of_hit l rfl⟩

theorem supported_high (r : Red d) (u : Supports M P i d) :
    first M P S ≠ b ∧ first M P S ≠ d := by
  obtain ⟨_,⟨U,t,e⟩,g⟩ := (u.and (read M P S)).exists
  have n := a.high_hit k h l s t (e.symm ▸ r)
  rwa [firstPureOfEventually g,e] at n

theorem supported_low (r : Red d) (u : Supports M P j d) :
    first M P S ≠ 7 - b ∧ first M P S ≠ d := by
  obtain ⟨_,⟨U,t,e⟩,g⟩ := (u.and (read M P S)).exists
  have n := a.low_hit k h l s t (e.symm ▸ r)
  rwa [firstPureOfEventually g,e] at n

theorem joint_high (r : Red d) (g : Joint M P Q d) (u : Supports M P i d) :
    first M Q S ≠ 7 - b := by
  obtain ⟨U,t,_,w⟩ := u.avoid (fun _ z ↦ a.high_iff k h l s z) r g
  have y := w.after S
  rw [(a.high_iff k h l s t.1).mp t] at y
  intro m
  rw [m] at y
  rcases k with rfl|rfl <;> contradiction

theorem joint_low (r : Red d) (g : Joint M P Q d) (u : Supports M P j d) :
    first M Q S ≠ b := by
  obtain ⟨U,t,_,w⟩ := u.avoid (fun _ z ↦ a.low_iff k h l s z) r g
  have y := w.after S
  rw [(a.low_iff k h l s t.1).mp t] at y
  intro m
  rw [m] at y
  rcases k with rfl|rfl <;> contradiction

end Isolated
end RACatalog.S0N2.RA79.PairSamples.CrossingGraph
