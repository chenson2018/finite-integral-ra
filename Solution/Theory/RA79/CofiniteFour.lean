/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Solution.Theory.RA79.FiniteRows

/-! # A finite deletion cannot leave three colours in 79₈₃

For one of the two extreme columns, the colour of the other extreme
misses every red entry. To prove this, use two witnesses at a middle
vertex agreeing with the limiting middle column on the exceptions.
Signed contacts then make all three red sets monochromatic off a finite
set, contradicting the matching in one column.
-/

@[expose] public section
namespace RACatalog.S0N2.RA79
open Deletion

namespace OffFinite.Rows
variable {X : Type*} {M : code.Rep X} {E : Finset X} {k : X → Fin 3} {x w : X}
  {i j : Fin 3} {g h : X → ℕ} (r : Rows M E k) (p : OffFinite M E k)

private def Column (M : code.Rep X) (g : X → ℕ) :=
  ∀ x y, code.cyc (M.L x y) (g y) (g x) = true

private theorem avoid (cg : Column M g) {x y : X} (rx : Red (g x)) (xy : M.L x y = g x) :
    ¬ Red (g y) := by
  intro ry
  have t := cg x y
  rw [xy] at t
  rcases rx with a|a <;> rcases ry with b|b <;> rw [a,b] at t <;> contradiction

private theorem high : Column M r.a := fun x y ↦ (r.edges x y).1
private theorem low : Column M r.b := fun x y ↦ (r.edges x y).2.1
private theorem mid : Column M r.c := fun x y ↦ (r.edges x y).2.2

private theorem side (x : X) :
    (r.c x = 4 → Red (r.a x)) ∧ (r.c x = 3 → Red (r.b x)) := by
  obtain ⟨a,b,_,_,_,u,v⟩ := r.rows x
  constructor
  · intro c
    exact a.resolve_right fun e ↦ by rw [e,c] at u; contradiction
  · intro c
    exact b.resolve_right fun e ↦ by rw [e,c] at v; contradiction

private theorem cover (x : X) : Red (r.a x) ∨ Red (r.b x) ∨ Red (r.c x) := by
  obtain ⟨_,_,n,b,_⟩ := r.rows x
  obtain ⟨a,h⟩ := r.side x
  unfold Red at *
  omega

include p in
/-- If the middle vertex has the indicated blue direction, the opposite
extreme's colour cannot see this column in red. Both witnesses are ordinary
because their labels to w disagree with the middle column. -/
private theorem exclude (cg : Column M g) (cw : Blue (r.c w))
    (side : ∀ y, r.c y = r.c w → Red (g y))
    (color : ∀ y, y ∉ E → k y = j → Red (g y) ∨ Red (r.c y))
    (ow : w ∉ E) (kw : k w = 2) (agree : ∀ y ∈ E, M.L y w = r.c y)
    (oj : j ≠ 2) (ox : x ∉ E) (kx : k x = j) (rx : Red (g x)) : False := by
  have ne : x ≠ w := fun e ↦ oj (kx.symm.trans ((congrArg k e).trans kw))
  obtain ⟨z,xz,wz⟩ := bracket M rx (br cw) ne
  have zw : M.L z w = r.c w := by rw [flip M (br cw) wz,bd cw]
  have ng := avoid cg rx xz
  have nz : r.c z ≠ r.c w := fun e ↦ ng (side z e)
  have oz : z ∉ E := fun m ↦ nz ((agree z m).symm.trans zw)
  have rz : Red (r.c z) := by
    have valid : ∀ a b : Fin 5, Blue a.val → b.val ≠ a.val →
        code.cyc a.val a.val b.val = true → Red b.val := by
      unfold Blue Red
      decide +kernel
    have t := r.mid z w
    rw [zw] at t
    exact valid ⟨_,(r.rows w).2.2.2.1⟩ ⟨_,(r.rows z).2.2.2.1⟩ cw nz t
  have zj := p ox oz (xz.symm ▸ rx)
  have z2 := (r.colors z oz).2.2 rz
  have rw' := side w rfl
  obtain ⟨t,zt,wt⟩ := both rz rw' (mt (M.eq_zero_iff z w).mpr
    (by rw [zw]; unfold Blue at cw; omega)) (by rw [zw]; exact fun a ↦ rb a cw rfl)
  have ct := avoid r.mid rz zt
  have gt := avoid cg rw' wt
  have ot : t ∉ E := fun m ↦ ct ((agree t m) ▸ reverseRed M (wt.symm ▸ rw'))
  have tn := p oz ot (zt.symm ▸ rz)
  have tw := p ow ot (wt.symm ▸ rw')
  exact (color t ot (by omega)).elim gt ct

include p in
private theorem missed :
    (∀ x, x ∉ E → k x = 1 → ¬ Red (r.a x)) ∨
    (∀ x, x ∉ E → k x = 0 → ¬ Red (r.b x)) := by
  classical
  by_contra! bad
  obtain ⟨⟨x,ox,kx,rx⟩,y,oy,ky,ry⟩ := bad
  obtain ⟨w,ow,kw,a⟩ := r.middle E
  have blue : Blue (r.c w) := by
    obtain ⟨_,_,n,h,_⟩ := r.rows w
    have := (r.colors w ow).2.2
    unfold Red at this
    unfold Blue
    omega
  rcases blue with e|e
  · apply r.exclude p r.low (.inl e) (fun z h ↦ (r.side z).2 (h.trans e)) _ ow kw a
      (by decide) oy ky ry
    intro z oz hz
    exact (r.cover z).resolve_left fun u ↦ (r.colors z oz).1 u hz
  · apply r.exclude p r.high (.inr e) (fun z h ↦ (r.side z).1 (h.trans e)) _ ow kw a
      (by decide) ox kx rx
    intro z oz hz
    rcases r.cover z with u|u|u
    · exact .inl u
    · exact ((r.colors z oz).2.1 u hz).elim
    · exact .inr u

include p in
/-- Two applications of signed contacts suffice. First the middle column
becomes monochromatic. Then the other extreme column does too. -/
private theorem finish (ch : Column M h) (ij : i ≠ j) (i2 : i ≠ 2) (j2 : j ≠ 2)
    (ci : ∀ x, x ∉ E → Red (g x) → k x ≠ i)
    (cj : ∀ x, x ∉ E → Red (h x) → k x ≠ j)
    (miss : ∀ x, x ∉ E → k x = j → ¬ Red (g x))
    (cover : ∀ x, Red (g x) ∨ Red (h x) ∨ Red (r.c x))
    (matchCol : ∃ t, (t = g ∨ t = h ∨ t = r.c) ∧
      ∀ F : Finset X, ¬ IndependentOff M F (fun x ↦ Red (t x))) : False := by
  obtain ⟨F,ef,s⟩ := p.signs
  obtain ⟨G,fg,u⟩ := (p.enlarge ef).signs
  have monoG (x) (o : x ∉ E) (a : Red (g x)) : k x = 2 := by
    have := ci x o a
    have : k x ≠ j := fun e ↦ miss x o e a
    omega
  have monoC (x) (o : x ∉ F) (a : Red (r.c x)) : k x = j := by
    by_contra ne
    obtain ⟨y,oy,hy,xy⟩ := s o j ne _ a
    have ny := cj y oy
    rcases cover y with b|b|b
    · exact miss y oy hy b
    · exact ny b hy
    · exact avoid r.mid a xy b
  have monoH (x) (o : x ∉ G) (a : Red (h x)) : k x = i := by
    by_contra ne
    obtain ⟨y,oy,hy,xy⟩ := u o i ne _ a
    rcases cover y with b|b|b
    · exact i2 (hy.symm.trans (monoG y (fun m ↦ oy (ef m)) b))
    · exact avoid ch a xy b
    · exact ij (hy.symm.trans (monoC y oy b))
  obtain ⟨t,q,bad⟩ := matchCol
  apply bad G
  intro x y tx ty ox oy red
  have fx : x ∉ F := fun m ↦ ox (fg m)
  have fy : y ∉ F := fun m ↦ oy (fg m)
  have ex : x ∉ E := fun m ↦ fx (ef m)
  have ey : y ∉ E := fun m ↦ fy (ef m)
  apply p ex ey red
  rcases q with rfl|rfl|rfl
  · exact (monoG _ ex tx).trans (monoG _ ey ty).symm
  · exact (monoH _ ox tx).trans (monoH _ oy ty).symm
  · exact (monoC _ fx tx).trans (monoC _ fy ty).symm

include r p in
theorem impossible : False := by
  rcases r.missed p with a|b
  · exact r.finish p r.low (i := 0) (j := 1) (by decide) (by decide) (by decide)
      (fun x o ↦ (r.colors x o).1) (fun x o ↦ (r.colors x o).2.1)
      a r.cover r.matching
  · obtain ⟨t,q,n⟩ := r.matching
    exact r.finish p r.high (i := 1) (j := 0) (by decide) (by decide) (by decide)
      (fun x o ↦ (r.colors x o).2.1) (fun x o ↦ (r.colors x o).1)
      b (fun x ↦ by have := r.cover x; tauto) ⟨t,by tauto,n⟩

end OffFinite.Rows

/-- Every cofinite induced red graph of a nonempty representation needs
at least four colours. -/
theorem noOffFinite {X : Type*} [Nonempty X] (M : code.Rep X)
    (E : Finset X) (k : X → Fin 3) : ¬ OffFinite M E k := by
  intro p
  obtain ⟨N,f,q,⟨r⟩⟩ := p.rowsExist
  exact r.impossible q

end RACatalog.S0N2.RA79
