/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Mathlib.Order.Filter.Ultrafilter.Basic
public import Solution.Theory.RA79.Separator

/-!
# Separate and joint sampling of two points

The ordered label samples from one ultrafilter and then the other.
A joint sample can correlate the two choices. We allow label zero
here, and read both witness legs towards the new point.
-/

@[expose] public section
namespace RACatalog.S0N2.RA79.PairSamples
open Filter
noncomputable section
variable {X Y : Type*} {M : code.Rep X} {P Q R : Ultrafilter X} {a b c : ℕ}

/-- An ultrafilter assigns a unique value to any map with finite range. -/
theorem choice (M : code.Rep X) (P Q : Ultrafilter X) :
    ∃ c : Fin 5, ∀ᶠ x in P, ∀ᶠ y in Q, M.L x y = c.val := by
  apply Ultrafilter.eventually_exists_iff.mp
  exact Eventually.of_forall fun x ↦ Ultrafilter.eventually_exists_iff.mp
    (Eventually.of_forall fun y ↦ ⟨⟨_,M.lt x y⟩,rfl⟩)

/-- Label from the first sample to the second in this sampling order. -/
def first (M : code.Rep X) (P Q : Ultrafilter X) := (choice M P Q).choose.val

theorem read (M : code.Rep X) (P Q : Ultrafilter X) :
    ∀ᶠ x in P, ∀ᶠ y in Q, M.L x y = first M P Q := (choice M P Q).choose_spec

theorem triangle (M : code.Rep X) (P Q R : Ultrafilter X) :
    code.cyc (first M P Q) (first M Q R) (first M P R) = true := by
  obtain ⟨x,f,g⟩ := ((read M P Q).and (read M P R)).exists
  obtain ⟨y,e,h⟩ := (f.and (read M Q R)).exists
  obtain ⟨z,i,j⟩ := (g.and h).exists
  rw [← e,← i,← j]
  exact M.cyc x z y

/-- A joint sample with the specified marginals, concentrated on one label. -/
def Joint (M : code.Rep X) (P Q : Ultrafilter X) (c : ℕ) :=
  ∃ D : Ultrafilter (X × X), D.map Prod.fst = P ∧ D.map Prod.snd = Q ∧
    ∀ᶠ u : X × X in D, M.L u.1 u.2 = c

theorem ofMaps (D : Ultrafilter Y) (p q : Y → X) (e : ∀ᶠ i in D, M.L (p i) (q i) = c) :
    Joint M (D.map p) (D.map q) c :=
  ⟨D.map (fun i ↦ (p i,q i)),Ultrafilter.map_map _ _ _,Ultrafilter.map_map _ _ _,e⟩

theorem separate (M : code.Rep X) (P Q : Ultrafilter X) : Joint M P Q (first M P Q) := by
  refine ⟨P.bind (fun x ↦ Q.map (fun y ↦ (x,y))),?_,?_,read M P Q⟩
  · apply Ultrafilter.ext
    intro s
    change (∀ᶠ x in P, ∀ᶠ _ : X in Q, x ∈ s) ↔ ∀ᶠ x in P, x ∈ s
    simp
  · apply Ultrafilter.ext
    intro s
    change (∀ᶠ _ : X in P, ∀ᶠ y in Q, y ∈ s) ↔ ∀ᶠ y in Q, y ∈ s
    simp

theorem pull {D : Ultrafilter Y} {p : Y → X} {t : X → Prop}
    (e : ∀ᶠ x in D.map p, t x) : ∀ᶠ i in D, t (p i) := e

namespace Joint
variable (h : Joint M P Q c)
include h

theorem reverse : Joint M Q P (code.conv c) := by
  obtain ⟨D,rfl,rfl,e⟩ := h
  exact ofMaps D Prod.snd Prod.fst (e.mono fun u f ↦ by
    rw [M.L_conv sound.lawful u.1 u.2,f])

theorem before (R : Ultrafilter X) :
    code.cyc (first M R P) c (first M R Q) = true := by
  obtain ⟨D,rfl,rfl,e⟩ := h
  obtain ⟨z,f,g⟩ := ((read M R (D.map Prod.fst)).and (read M R (D.map Prod.snd))).exists
  obtain ⟨u,i,j,k⟩ := (e.and ((pull f).and (pull g))).exists
  rw [← i,← j,← k]
  exact M.cyc z u.2 u.1

theorem after (R : Ultrafilter X) :
    code.cyc c (first M Q R) (first M P R) = true := by
  obtain ⟨D,rfl,rfl,e⟩ := h
  obtain ⟨u,i,f,g⟩ := (e.and ((pull (read M (D.map Prod.fst) R)).and
    (pull (read M (D.map Prod.snd) R)))).exists
  obtain ⟨z,j,k⟩ := (f.and g).exists
  rw [← i,← j,← k]
  exact M.cyc u.1 z u.2

theorem witness (ha : a < code.k) (hb : b < code.k) (ok : code.cyc a (code.conv b) c = true) :
    ∃ R, Joint M P R a ∧ Joint M Q R b := by
  classical
  obtain ⟨D,rfl,rfl,e⟩ := h
  have pick (u : X × X) : ∃ z, M.L u.1 u.2 = c → M.L u.1 z = a ∧ M.L u.2 z = b := by
    by_cases t : M.L u.1 u.2 = c
    · obtain ⟨z,i,j⟩ := M.wit u.1 u.2 a _ ha (sound.lawful.conv_lt hb) (by rwa [t])
      exact ⟨z,fun _ ↦ ⟨i,by rw [M.L_conv sound.lawful z u.2,j,sound.lawful.conv_conv hb]⟩⟩
    exact ⟨u.1,fun e ↦ (t e).elim⟩
  choose z hz using pick
  exact ⟨D.map z,ofMaps D Prod.fst z (e.mono fun u t ↦ (hz u t).1),
    ofMaps D Prod.snd z (e.mono fun u t ↦ (hz u t).2)⟩

end Joint
end
end RACatalog.S0N2.RA79.PairSamples
