/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Solution.Theory.RA79.EndTargetMaps

/-! # Four cyclically ordered columns are impossible -/

@[expose] public section
namespace RACatalog.S0N2.RA79.EndColumn
open Deletion PageCover PageCover.Probe

variable {X : Type*} {M : code.Rep X} {a b : ℕ}

/-- A directed red edge cannot always advance by one or two places modulo four.
A blue edge has a directed two-step red path in each direction, so its ends have
the same parity. Every red edge is spanned by two blue edges, leaving only a
two-place advance, incompatible with a directed red triangle. -/
private theorem noAdvance [Nonempty X] (r : Red a) (c : X → Fin 4)
    (advance : ∀ x y, M.L x y = a → c y = c x + 1 ∨ c y = c x + 2) : False := by
  have path (x y : X) (blue : Blue (M.L x y)) : c y ≠ c x + 1 := by
    have ne : x ≠ y := by
      rintro rfl
      rw [M.L_self] at blue
      contradiction
    obtain ⟨z, xz, yz⟩ := both r (rr r) ne (fun h ↦ rb h blue rfl)
    have skip : ∀ i j k : Fin 4, (j = i + 1 ∨ j = i + 2) →
        (k = j + 1 ∨ k = j + 2) → k ≠ i + 1 := by decide
    exact skip _ _ _ (advance _ _ xz) (advance _ _ ((rev (rr r) yz).trans (rd r)))
  have parity (x y : X) (blue : Blue (M.L x y)) : (c x).val % 2 = (c y).val % 2 := by
    have same : ∀ i j : Fin 4, j ≠ i + 1 → i ≠ j + 1 → i.val % 2 = j.val % 2 := by decide
    exact same _ _ (path x y blue) (path y x ((flip M blue rfl).symm ▸ br blue))
  have jump (x y : X) (h : M.L x y = a) : c y = c x + 2 := by
    obtain ⟨z, xz, zy⟩ := middle M (.inl rfl) (h.symm ▸ r)
    have even := (parity x z (.inl xz)).trans (parity z y (.inl zy))
    have opposite : ∀ i j : Fin 4, i.val % 2 = j.val % 2 →
        (j = i + 1 ∨ j = i + 2) → j = i + 2 := by decide
    exact opposite _ _ even (advance x y h)
  obtain ⟨x⟩ := ‹Nonempty X›
  obtain ⟨y, xy, _⟩ := extreme M r (.inl rfl) x ∅
  obtain ⟨z, yz, zx⟩ := complete r xy
  have impossible : ∀ i j k : Fin 4, j = i + 2 → k = j + 2 → i = k + 2 → False := by decide
  exact impossible _ _ _ (jump _ _ xy) (jump _ _ yz) (jump _ _ zx)

/-- Number each point by its first signed target. The two signed targets of
a point are consecutive, forcing the impossible red advance rule. -/
theorem noFour [Nonempty X] (k : Blue b) (n : ¬ Interleaving M b)
    [Fintype (Index M b)] (_h : Fintype.card (Index M b) = 4)
    (s : Fin 4 → Index M b) (surj : Function.Surjective s) (r : Red a)
    (one : ∀ i, target k r (pick (s i)) = s (i + 1))
    (two : ∀ i, target k (rr r) (pick (s i)) = s (i + 2)) : False := by
  have diff : a ≠ 3 - a := by unfold Red at r; omega
  choose c first using fun x : X ↦ surj (target k r (atPoint M x))
  have pos (x : X) : (atPoint M x).L (pick (s (c x))) = a :=
    (hit k n r _ _).mpr (first x).symm
  have neg (x : X) : (atPoint M x).L (pick (s (c x + 1))) = 3 - a := by
    obtain ⟨j, hj⟩ := surj (target k (rr r) (atPoint M x))
    have back := (hit k n (rr r) (atPoint M x) (s j)).mpr hj.symm
    have u := (hit k n r _ _).mpr (one j)
    have v := (hit k n (rr r) _ _).mpr (two (c x))
    have next : ∀ i j : Fin 4, i ≠ j → i ≠ j + 1 → j ≠ i + 2 → j = i + 1 := by decide
    suffices j = c x + 1 by rwa [← this]
    apply next
    · intro e
      rw [← e] at back
      exact diff ((pos x).symm.trans back)
    · intro e
      rw [← e] at u
      exact distinct (back.symm ▸ rr r) r (pos x) u
    · intro e
      rw [← e] at v
      exact distinct ((pos x).symm ▸ r) (rr r) back v
  apply noAdvance (M := M) r c
  intro x y xy
  have e : (atPoint M x).L (atPoint M y) = a :=
    (read (atPoint M y) x).exists.choose_spec.symm.trans xy
  have red : Red ((atPoint M x).L (atPoint M y)) := e.symm ▸ r
  have forward : ∀ i j : Fin 4, i ≠ j → i ≠ j + 1 → j = i + 1 ∨ j = i + 2 := by decide
  apply forward
  · intro eq
    have f := pos x
    rw [eq] at f
    exact distinct red r f (pos y)
  · intro eq
    have f := pos x
    rw [eq] at f
    have t := (cycle red (f.symm ▸ r) ((neg y).symm ▸ rr r)).2
    exact diff (e.symm.trans (t.symm.trans (neg y)))

end RACatalog.S0N2.RA79.EndColumn
