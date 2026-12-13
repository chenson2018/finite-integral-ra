/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Solution.Theory.RA79.BlueMatching

/-!
# Rectangles of red pairs at opposite ends

A common middle in ordered blue comparisons forces an entire red
rectangle. When a red ordered comparison fails to hold uniformly
on a rectangle, its two-step red witnesses give a third probe.
-/

@[expose] public section
namespace RACatalog.S0N2.RA79.PairSamples
open Filter Deletion
variable {X : Type*} {M : code.Rep X} {b a : ℕ} {H L W : Ultrafilter X}

theorem redRectangle [Nonempty X] (k : Blue b) (hi : AtEnd M b H)
    (lo : AtEnd M (7 - b) L) (u : first M H W = b) (v : first M L W = 7 - b) :
    ∀ᶠ p in (H : Filter X) ×ˢ (L : Filter X), Red (M.L p.1 p.2) := by
  obtain ⟨F,test⟩ := uncovered M
  have h := read M H W
  have l := read M L W
  rw [u] at h
  rw [v] at l
  apply ((h.and (hi F)).prod_mk (l.and (lo F))).mono
  rintro ⟨x,y⟩ ⟨⟨g,r⟩,f,s⟩
  obtain ⟨z,xz,yz⟩ := (g.and f).exists
  obtain ⟨p,i,m,n⟩ := test x y
  by_contra e
  have t := step M (br k) (flip M k ((r p i).resolve_left m)) ((s p i).resolve_left n) e
  have w := step M k xz ((flip M (br k) yz).trans (bd k)) e
  unfold Blue at k
  omega

private theorem Joint.fixed {P Q : Ultrafilter X} (j : Joint M P Q a)
    {z : X} (h : ¬ ∀ᶠ t in Q, z ≠ t) : ∀ᶠ x in P, M.L x z = a := by
  obtain ⟨D,rfl,rfl,f⟩ := j
  have g := pull (Ultrafilter.eventually_not.mpr h)
  exact (f.and g).mono fun p t ↦ by rw [not_ne_iff.mp t.2]; exact t.1

theorem nonuniformPath (hi : AtEnd M b H) (lo : AtEnd M (7 - b) L)
    (r : Red a) (d : first M H L = a)
    (fail : ¬ ∀ᶠ p in (H : Filter X) ×ˢ (L : Filter X), M.L p.1 p.2 = a) :
    ∃ Z, Escapes Z ∧ Joint M H Z a ∧ Joint M L Z (3 - a) := by
  classical
  let F := (H : Filter X) ×ˢ (L : Filter X)
  let G := F ⊓ principal {p | M.L p.1 p.2 ≠ a}
  have bad : ∃ᶠ p in F, M.L p.1 p.2 ≠ a := by
    intro h
    exact fail (h.mono fun _ t ↦ not_not.mp t)
  have ne : G.NeBot := frequently_iff_neBot.mp bad
  let D := Ultrafilter.of G
  have sub : (D : Filter _) ≤ F := (Ultrafilter.of_le G).trans inf_le_left
  have dh : D.map Prod.fst = H := Ultrafilter.eq_of_le (tendsto_fst.mono_left sub)
  have dl : D.map Prod.snd = L := Ultrafilter.eq_of_le (tendsto_snd.mono_left sub)
  have neq : ∀ᶠ p : X × X in D, M.L p.1 p.2 ≠ a :=
    (Ultrafilter.of_le G) (mem_inf_principal.mpr (Eventually.of_forall fun _ t ↦ t))
  obtain ⟨c,g⟩ := Ultrafilter.eventually_exists_iff.mp
    (show ∀ᶠ p : X × X in D, ∃ c : Fin 5, M.L p.1 p.2 = c.val from
      Eventually.of_forall fun p ↦ ⟨⟨_,M.lt _ _⟩,rfl⟩)
  have j : Joint M H L c.val := ⟨D,dh,dl,g⟩
  have : Nonempty X := ⟨(g.exists.choose).1⟩
  obtain ⟨F₀,test⟩ := uncovered M
  have h := hi F₀
  have l := lo F₀
  rw [← dh] at h
  rw [← dl] at l
  obtain ⟨p,f,n,t,u⟩ := (g.and (neq.and ((pull h).and (pull l)))).exists
  have nz : c.val ≠ 0 := by
    intro zero
    have eq := (M.eq_zero_iff _ _).mp (f.trans zero)
    obtain ⟨z,m,x,y⟩ := test p.1 p.2
    have e := (t z m).resolve_left x
    have o := (u z m).resolve_left y
    rw [eq] at e
    omega
  have diff : c.val ≠ a := fun e ↦ n (f.trans e)
  have ok : code.cyc a (code.conv (3 - a)) c.val = true := by
    have ran := c.isLt
    have v : c.val = 1 ∨ c.val = 2 ∨ c.val = 3 ∨ c.val = 4 := by omega
    rcases r with rfl|rfl <;> rcases v with e|e|e|e <;> rw [e] <;> first | decide | omega
  obtain ⟨Z,hz,lz⟩ := j.witness (a := a) (b := 3 - a)
    (by change a < 5; unfold Red at r; omega) (by change 3 - a < 5; omega) ok
  refine ⟨Z,fun z ↦ ?_,hz,lz⟩
  by_contra o
  obtain ⟨x,xz,q⟩ := ((hz.fixed o).and (read M H L)).exists
  obtain ⟨y,yz,xy⟩ := ((lz.fixed o).and q).exists
  have tri := M.cyc x z y
  rw [xz,yz,xy,d] at tri
  rcases r with rfl|rfl <;> contradiction

end RACatalog.S0N2.RA79.PairSamples
