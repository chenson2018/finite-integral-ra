/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Solution.Theory.RA79.UniformBlue

/-!
# Uniform blue matchings from two contact exclusions

Use arbitrary couplings for the red pairs. A missing contact across
the ends supplies sets with all ordinary pairs blue in the same direction.
The two finite exclusions used as hypotheses prohibit a full row or
column, and a two-by-two all-red square.
-/

@[expose] public section
namespace RACatalog.S0N2.RA79.PairSamples
open Filter Deletion
variable {X : Type*} {M : code.Rep X} {b : ℕ} {H L : Ultrafilter X}

def JointRed (M : code.Rep X) (H L : Ultrafilter X) : Prop :=
  ∃ d, Red d ∧ Joint M H L d

theorem jointRed_iff : JointRed M H L ↔
    ∃ᶠ p in (H : Filter X) ×ˢ (L : Filter X), Red (M.L p.1 p.2) := by
  let F := (H : Filter X) ×ˢ (L : Filter X)
  constructor
  · rintro ⟨d,r,D,rfl,rfl,e⟩ m
    obtain ⟨s,a,t,c,h⟩ := eventually_prod_iff.mp m
    obtain ⟨p,eq,u,v⟩ := (e.and ((pull a).and (pull c))).exists
    apply h u v
    change Red (M.L p.1 p.2)
    rwa [eq]
  · intro m
    let G := F ⊓ principal {p | Red (M.L p.1 p.2)}
    have ne : G.NeBot := frequently_iff_neBot.mp m
    let D := Ultrafilter.of G
    have sub : (D : Filter _) ≤ F := (Ultrafilter.of_le G).trans inf_le_left
    have fst : D.map Prod.fst = H := Ultrafilter.eq_of_le (tendsto_fst.mono_left sub)
    have snd : D.map Prod.snd = L := Ultrafilter.eq_of_le (tendsto_snd.mono_left sub)
    have r : ∀ᶠ p : X × X in D, Red (M.L p.1 p.2) :=
      (Ultrafilter.of_le G) (mem_inf_principal.mpr (Eventually.of_forall fun _ t ↦ t))
    have u : ∀ᶠ p : X × X in D, ∃ d : Fin 5, Red d.val ∧ M.L p.1 p.2 = d.val :=
      r.mono fun _ t ↦ ⟨⟨_,M.lt _ _⟩,t,rfl⟩
    obtain ⟨d,v⟩ := Ultrafilter.eventually_exists_iff.mp u
    obtain ⟨_,a,_⟩ := v.exists
    exact ⟨_,a,D,fst,snd,v.mono fun _ t ↦ t.2⟩

theorem blueRectangle [Nonempty X] (k : Blue b) (h : AtEnd M b H)
    (l : AtEnd M (7 - b) L) (m : ¬ JointRed M H L) :
    ∀ᶠ p in (H : Filter X) ×ˢ (L : Filter X), M.L p.2 p.1 = b := by
  have blue : ∀ᶠ p in (H : Filter X) ×ˢ (L : Filter X), ¬ Red (M.L p.1 p.2) := by
    by_contra bad
    exact m (jointRed_iff.mpr bad)
  obtain ⟨G,u⟩ := uncovered M
  apply (blue.and ((h G).prod_mk (l G))).mono
  rintro ⟨x,y⟩ ⟨a,c,d⟩
  obtain ⟨p,w,f,g⟩ := u x y
  exact step M k ((flip M (br k) ((d p w).resolve_left g)).trans (bd k))
    ((c p w).resolve_left f) (mt (reverseRed M) a)

private theorem matchThree (R : Fin 3 → Fin 3 → Prop)
    (row : ∀ i, ¬ (R i 0 ∧ R i 1 ∧ R i 2))
    (col : ∀ j, ¬ (R 0 j ∧ R 1 j ∧ R 2 j))
    (square : ∀ i j u v, i ≠ j → u ≠ v → ¬ (R i u ∧ R i v ∧ R j u ∧ R j v)) :
    ∃ f : Fin 3 → Fin 3, Function.Bijective f ∧ ∀ i, ¬ R i (f i) := by
  by_contra! none
  let f (a b c i : Fin 3) := if i = 0 then a else if i = 1 then b else c
  have perm (a b c : Fin 3) (h : Function.Bijective (f a b c)) :
      R 0 a ∨ R 1 b ∨ R 2 c := by
    obtain ⟨i,e⟩ := none _ h
    rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl|rfl|rfl
    · exact .inl e
    · exact .inr (.inl e)
    · exact .inr (.inr e)
  have := perm 0 1 2 (by
    unfold Function.Bijective Function.Injective Function.Surjective f
    decide)
  have := perm 0 2 1 (by
    unfold Function.Bijective Function.Injective Function.Surjective f
    decide)
  have := perm 1 0 2 (by
    unfold Function.Bijective Function.Injective Function.Surjective f
    decide)
  have := perm 1 2 0 (by
    unfold Function.Bijective Function.Injective Function.Surjective f
    decide)
  have := perm 2 0 1 (by
    unfold Function.Bijective Function.Injective Function.Surjective f
    decide)
  have := perm 2 1 0 (by
    unfold Function.Bijective Function.Injective Function.Surjective f
    decide)
  have := row 0
  have := col 0
  have := row 1
  have := col 1
  have := row 2
  have := col 2
  have := square 0 1 0 1 (by decide) (by decide)
  have := square 0 1 0 2 (by decide) (by decide)
  have := square 0 1 1 2 (by decide) (by decide)
  have := square 0 2 0 1 (by decide) (by decide)
  have := square 0 2 0 2 (by decide) (by decide)
  have := square 0 2 1 2 (by decide) (by decide)
  have := square 1 2 0 1 (by decide) (by decide)
  have := square 1 2 0 2 (by decide) (by decide)
  have := square 1 2 1 2 (by decide) (by decide)
  grind only

/-- A permutation of the low probes, with a full rectangle of blue edges
on each matched pair. The two triple exclusions and the square exclusion
are hypotheses. No simultaneous joint realization is assumed. -/
theorem blueMatching [Nonempty X] (k : Blue b) (P Q : Fin 3 → Ultrafilter X)
    (hi : ∀ i, AtEnd M b (P i)) (lo : ∀ j, AtEnd M (7 - b) (Q j))
    (row : ∀ i, ¬ ∀ j, JointRed M (P i) (Q j))
    (col : ∀ j, ¬ ∀ i, JointRed M (P i) (Q j))
    (square : ∀ i j u v, i ≠ j → u ≠ v →
      ¬ (JointRed M (P i) (Q u) ∧ JointRed M (P i) (Q v) ∧
        JointRed M (P j) (Q u) ∧ JointRed M (P j) (Q v))) :
    ∃ f : Fin 3 → Fin 3, Function.Bijective f ∧
      ∀ i, ∃ S ∈ P i, ∃ T ∈ Q (f i), ∀ x ∈ S, ∀ y ∈ T, M.L y x = b := by
  have three {R : Fin 3 → Prop} (h : ¬ ∀ i, R i) : ¬ (R 0 ∧ R 1 ∧ R 2) := by
    rintro ⟨a,c,d⟩
    apply h
    intro i
    rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl|rfl|rfl <;> assumption
  obtain ⟨f,inj,avoid⟩ := matchThree (fun i j ↦ JointRed M (P i) (Q j))
    (fun i ↦ three (row i)) (fun j ↦ three (col j)) square
  refine ⟨f,inj,fun i ↦ ?_⟩
  obtain ⟨S,s,T,t,e⟩ := eventually_prod_iff.mp
    (blueRectangle k (hi i) (lo (f i)) (avoid i))
  exact ⟨{x | S x},s,{y | T y},t,fun _ u _ v ↦ e u v⟩

end RACatalog.S0N2.RA79.PairSamples
