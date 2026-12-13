/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Solution.Theory.RA79.PairSamples

/-!
# Inserting samples between two linked witness choices

When the original pair is sampled in order, we may sample additional
points between its two endpoints. The witness depends only on the endpoints.
One function on all ultrafilters therefore passes the triangle tests for
all jointly attainable labels between intermediate points.
-/

@[expose] public section
namespace RACatalog.S0N2.RA79.PairSamples
open Filter
variable {X : Type*} {M : code.Rep X} {P Q : Ultrafilter X} {a b : ℕ}

/-- A simultaneous description of a witness and its labels from samples
inserted between the two original points. -/
structure Intermediate (M : code.Rep X) (P Q R : Ultrafilter X)
    (a b : ℕ) (m : Ultrafilter X → ℕ) : Prop where
  left : Joint M P R a
  right : Joint M Q R b
  possible : ∀ D, Joint M D R (m D)
  start : ∀ D, code.cyc (first M P D) (m D) a = true
  finish : ∀ D, code.cyc (first M D Q) b (m D) = true
  respect : ∀ {D E c}, Joint M D E c → code.cyc c (m E) (m D) = true

theorem intermediate (ha : a < code.k) (hb : b < code.k)
    (ok : code.cyc a (code.conv b) (first M P Q) = true) :
    ∃ R m, Intermediate M P Q R a b m := by
  classical
  have pick (x y : X) : ∃ z, M.L x y = first M P Q → M.L x z = a ∧ M.L y z = b := by
    by_cases t : M.L x y = first M P Q
    · obtain ⟨z,i,j⟩ := M.wit x y a _ ha (sound.lawful.conv_lt hb) (by rwa [t])
      exact ⟨z,fun _ ↦ ⟨i,by rw [M.L_conv sound.lawful z y,j,sound.lawful.conv_conv hb]⟩⟩
    exact ⟨x,fun e ↦ (t e).elim⟩
  choose z hz using pick
  have legs := (read M P Q).mono fun x e ↦ e.mono fun y t ↦ hz x y t
  let R := P.bind fun x ↦ Q.map (z x)
  have mid (D : Ultrafilter X) : ∃ c : Fin 5,
      ∀ᶠ x in P, ∀ᶠ t in D, ∀ᶠ y in Q, M.L t (z x y) = c.val := by
    apply Ultrafilter.eventually_exists_iff.mp
    exact Eventually.of_forall fun x ↦ Ultrafilter.eventually_exists_iff.mp
      (Eventually.of_forall fun t ↦ Ultrafilter.eventually_exists_iff.mp
        (Eventually.of_forall fun y ↦ ⟨⟨_,M.lt t (z x y)⟩,rfl⟩))
  choose m hm using mid
  refine ⟨R,fun D ↦ (m D).val,?_,?_,?_,?_,?_,?_⟩
  · refine ⟨P.bind (fun x ↦ Q.map fun y ↦ (x,z x y)),?_,rfl,?_⟩
    · apply Ultrafilter.ext
      intro s
      change (∀ᶠ x in P, ∀ᶠ _ : X in Q, x ∈ s) ↔ ∀ᶠ x in P, x ∈ s
      simp
    · exact legs.mono fun _ e ↦ e.mono fun _ t ↦ t.1
  · refine ⟨P.bind (fun x ↦ Q.map fun y ↦ (y,z x y)),?_,rfl,?_⟩
    · apply Ultrafilter.ext
      intro s
      change (∀ᶠ _ : X in P, ∀ᶠ y in Q, y ∈ s) ↔ ∀ᶠ y in Q, y ∈ s
      simp
    · exact legs.mono fun _ e ↦ e.mono fun _ t ↦ t.2
  · intro D
    refine ⟨P.bind (fun x ↦ D.bind fun t ↦ Q.map fun y ↦ (t,z x y)),?_,?_,hm D⟩
    · apply Ultrafilter.ext
      intro s
      change (∀ᶠ _ : X in P, ∀ᶠ t in D, ∀ᶠ _ : X in Q, t ∈ s) ↔ ∀ᶠ t in D, t ∈ s
      simp
    · apply Ultrafilter.ext
      intro s
      change (∀ᶠ x in P, ∀ᶠ _ : X in D, ∀ᶠ y in Q, z x y ∈ s) ↔
        ∀ᶠ x in P, ∀ᶠ y in Q, z x y ∈ s
      simp
  · intro D
    obtain ⟨x,i,j,k⟩ := (legs.and ((hm D).and (read M P D))).exists
    obtain ⟨t,h,l⟩ := (j.and k).exists
    obtain ⟨y,u,v⟩ := (i.and h).exists
    rw [← l,← v,← u.1]
    exact M.cyc x (z x y) t
  · intro D
    obtain ⟨x,i,j⟩ := (legs.and (hm D)).exists
    obtain ⟨t,h,l⟩ := (j.and (read M D Q)).exists
    obtain ⟨y,u,v,w⟩ := (i.and (h.and l)).exists
    rw [← w,← v,← u.2]
    exact M.cyc t (z x y) y
  · rintro D E c ⟨W,rfl,rfl,e⟩
    obtain ⟨x,i,j⟩ := ((hm (W.map Prod.fst)).and (hm (W.map Prod.snd))).exists
    obtain ⟨t,h,l,r⟩ := (e.and ((pull i).and (pull j))).exists
    obtain ⟨y,u,v⟩ := (l.and r).exists
    rw [← h,← u,← v]
    exact M.cyc t.1 (z x y) t.2

end RACatalog.S0N2.RA79.PairSamples
