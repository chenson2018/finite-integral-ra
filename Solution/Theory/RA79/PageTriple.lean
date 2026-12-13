/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Solution.Theory.RA79.PageCount
public import Solution.Theory.RA79.Aligned

/-! # Separate endpoints for the three roles of a return -/

@[expose] public section
namespace RACatalog.S0N2.RA79.PageCover
open Deletion

variable {X ι : Type*} {M : code.Rep X} {d : ℕ} {u v : ι → X} {F : Finset ι}

/-- Pages completing a pair of roles cannot share either endpoint in
the same position if the test separates their signed contacts. -/
private theorem separate {s t x y z w : X} (r : Red d)
    (p : OnPage M d x y s) (q : OnPage M d z w t)
    (avoid : ∀ a, a = x ∨ a = y → Red (M.L a s) → M.L a s ≠ M.L a t) :
    x ≠ z ∧ y ≠ w := by
  constructor
  · rintro rfl
    exact avoid x (.inl rfl) (reverseRed M (p.2.symm ▸ r))
      ((rev r p.2).trans (rev r q.2).symm)
  rintro rfl
  exact avoid y (.inr rfl) (p.1.symm ▸ r) (p.1.trans q.1.symm)

namespace Family

variable (a : Family M d F u v)
include a

/-- Enlarge any sample to distinguish all three roles, for every choice
of covering pages and every return on a further enlargement. -/
theorem tripleTest (T : Finset X) :
    ∃ G : Finset X, T ⊆ G ∧ ∀ D, G ⊆ D → ∀ l h w, Return M D l h w →
      ∀ i ∈ F, ∀ j ∈ F, ∀ k ∈ F,
        OnPage M d (u i) (v i) l → OnPage M d (u j) (v j) h →
        OnPage M d (u k) (v k) w →
        (u i ≠ u j ∧ v i ≠ v j) ∧ (u i ≠ u k ∧ v i ≠ v k) ∧
        (u j ≠ u k ∧ v j ≠ v k) := by
  classical
  let E := T ∪ F.image u ∪ F.image v
  obtain ⟨G,sub,test⟩ := roleContacts M E
  refine ⟨G,fun x hx ↦ sub (by simp [E,hx]),fun D inc l h w ret i mi j mj k _ p q b ↦ ?_⟩
  have r : Return M G l h w := ⟨ret.edge,ret.up,ret.down,
    fun x hx ↦ ret.low x (inc hx),fun x hx ↦ ret.high x (inc hx)⟩
  have mem {n : ι} (m : n ∈ F) {x : X} (e : x = u n ∨ x = v n) : x ∈ E := by
    rcases e with rfl|rfl <;> simp [E,Finset.mem_image_of_mem _ m]
  have avoid {x s t : X} (red : Red (M.L x s))
      (hit : ∃ y ∈ G, M.L x y = M.L x s ∧ Red (M.L y t)) :
      M.L x s ≠ M.L x t := by
    obtain ⟨y,_,xy,yt⟩ := hit
    exact fun e ↦ comparable M red xy e.symm yt
  exact ⟨separate a.red p q fun x e c ↦ avoid c (((test l h w r x (mem mi e)).1 c).1),
    separate a.red p b fun x e c ↦ avoid c (((test l h w r x (mem mi e)).1 c).2),
    separate a.red q b fun x e c ↦ avoid c (((test l h w r x (mem mj e)).2.1 c).2)⟩

/-- Above any given sample the cover realizes a return on three pages
with pairwise distinct tails and pairwise distinct heads. -/
theorem triple [Nonempty X] (T : Finset X) :
    ∃ l h w, Return M T l h w ∧ ∃ i ∈ F, ∃ j ∈ F, ∃ k ∈ F,
      OnPage M d (u i) (v i) l ∧ OnPage M d (u j) (v j) h ∧
      OnPage M d (u k) (v k) w ∧
      (u i ≠ u j ∧ v i ≠ v j) ∧ (u i ≠ u k ∧ v i ≠ v k) ∧
      (u j ≠ u k ∧ v j ≠ v k) := by
  obtain ⟨G,sub,test⟩ := a.tripleTest T
  obtain ⟨x⟩ := ‹Nonempty X›
  obtain ⟨l,h,w,r,_⟩ := returns M x a.red a.red G
  obtain ⟨i,mi,p⟩ := a.cover l
  obtain ⟨j,mj,q⟩ := a.cover h
  obtain ⟨k,mk,b⟩ := a.cover w
  exact ⟨l,h,w,⟨r.edge,r.up,r.down,fun y m ↦ r.low y (sub m),fun y m ↦ r.high y (sub m)⟩,
    i,mi,j,mj,k,mk,p,q,b,test G (Finset.Subset.refl _) l h w r i mi j mj k mk p q b⟩

end Family
end RACatalog.S0N2.RA79.PageCover
