/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Solution.Theory.RA79.HexagonColours
public import Solution.Theory.RA79.HexagonExternal0
public import Solution.Theory.RA79.HexagonExternal1
public import Solution.Theory.RA79.HexagonExternal2
public import Solution.Theory.RA79.HexagonExternal3

/-!
# An external probe and a separated partner

A monochromatic edge has endpoints hitting the cycle only on opposite
sides. The first four tests of `rectangle/hexextra.py` force one of the
four signed targets of these endpoints to miss its opposite side.
Choose such a probe as high and orient a hit to the first high vertex.
-/

@[expose] public section
namespace RACatalog.S0N2.RA79.PairSamples.Hexagon
open Filter Deletion
variable {X : Type*} {M : code.Rep X} {b d : ℕ} {H L : Fin 3 → Ultrafilter X}

private theorem outsideZero (c : Hexagon M b H L) (k : Blue b)
    (r : Red d) (s : Signs M H L d) {x y : X}
    (xl : ∀ i, first M (pure x) (L i) = 7 - b)
    (yh : ∀ i, first M (pure y) (H i) = b)
    (u : first M (pure x) (H 0) = d) (v : LowColour M L d (pure y) 0)
    (xy : Red (M.L x y)) : Outside M b H L := by
  have sign : M.L x y = d ∨ M.L x y = 3 - d := by unfold Red at r xy; omega
  rcases v with v|v <;> rcases sign with a|a
  · exact c.external0 k r s xl yh u v a
  · exact c.external1 k r s xl yh u v a
  · exact c.external2 k r s xl yh u v a
  exact c.external3 k r s xl yh u v a

private theorem outsidePositive (c : Hexagon M b H L) (k : Blue b)
    (r : Red d) (s : Signs M H L d) {x y : X} {i : Fin 3}
    (xl : ∀ j, first M (pure x) (L j) = 7 - b)
    (yh : ∀ j, first M (pure y) (H j) = b)
    (u : first M (pure x) (H i) = d) (v : LowColour M L d (pure y) i)
    (xy : Red (M.L x y)) : Outside M b H L := by
  have z := (c.rotate i).outsideZero k r (s.rotate i) (x := x) (y := y)
    (fun j ↦ xl _) (fun j ↦ yh _) (by simpa using u)
    (by simpa only [LowColour,add_zero,zero_add] using v) xy
  rcases z with ⟨P,p,m⟩|⟨Q,q,m⟩
  · exact .inl ⟨P,p,fun j ↦ by simpa using m (j-i)⟩
  exact .inr ⟨Q,q,fun j ↦ by simpa using m (j-i)⟩

/-- There is an external probe for the given six vertices, before
changing their order or the names of the ends. -/
theorem outside (c : Hexagon M b H L) (k : Blue b) : Outside M b H L := by
  obtain ⟨d,r,s⟩ := c.signs k
  obtain ⟨i,x,y,xy,h,l,xl,yh⟩ := c.disjoint k r s
  rcases h with h|h
  · exact c.outsidePositive k r s xl yh h l xy
  have v : LowColour M (fun j ↦ L (-j - 1)) (3 - d) (pure y) (-(i + 2)) := by
    simp only [LowColour]
    rw [rd r, (by decide : ∀ i : Fin 3, -(-(i + 2)) - 1 = i + 1) i,
      (by decide : ∀ i : Fin 3, -(-(i + 2) + 1) - 1 = i) i]
    exact Or.symm l
  have z := c.reflect.outsidePositive k (rr r) (s.reflect r) (x := x) (y := y)
    (fun j ↦ xl _) (fun j ↦ yh _) (by simpa using h) v xy
  rcases z with ⟨P,p,m⟩|⟨Q,q,m⟩
  · refine .inl ⟨P,p,fun j ↦ ?_⟩
    simpa only [neg_neg,show j + 1 - 1 = j by omega] using m (-(j+1))
  exact .inr ⟨Q,q,fun j ↦ by simpa using m (-j)⟩

/-- Normalize the signed hit of an external high probe. This preserves
the probe itself and leaves its reciprocal partner unrestricted. -/
theorem normalizeExternal (c : Hexagon M b H L) (k : Blue b)
    {P : Ultrafilter X} (miss : ∀ i, first M P (L i) = 7 - b) :
    ∃ d G J, Red d ∧ Hexagon M b G J ∧ Signs M G J d ∧ first M P (G 0) = d ∧
      ∀ i, first M P (J i) = 7 - b := by
  obtain ⟨d,r,s⟩ := c.signs k
  obtain ⟨i,t⟩ := c.hit k P
  have hit := t.resolve_right fun red ↦ rb red (br k) (miss i)
  by_cases pos : first M P (H i) = d
  · exact ⟨d,_,_,r,c.rotate i,s.rotate i,by simpa using pos,fun j ↦ miss _⟩
  have neg : first M P (H i) = 3 - d := by unfold Red at hit r; omega
  exact ⟨_,_,_,rr r,(c.rotate i).reflect,(s.rotate i).reflect r,by simpa using neg,
    fun j ↦ miss _⟩

/-- An induced six-cycle supplies a normalized external high probe
and a separator with a low partner, allowing exchange of the ends. -/
theorem external (c : Hexagon M b H L) (k : Blue b) :
    ∃ (a d : ℕ) (G J : Fin 3 → Ultrafilter X) (P Q S : Ultrafilter X),
      Blue a ∧ Red d ∧ Hexagon M a G J ∧ Signs M G J d ∧ Separates M P Q S a ∧
      first M P (G 0) = d ∧ ∀ i, first M P (J i) = 7 - a := by
  have pick : ∃ (a : ℕ) (E F : Fin 3 → Ultrafilter X) (P : Ultrafilter X),
      Blue a ∧ Hexagon M a E F ∧ AtEnd M a P ∧ ∀ i, first M P (F i) = 7 - a := by
    rcases c.outside k with ⟨P,p,m⟩|⟨P,p,m⟩
    · exact ⟨_,_,_,P,k,c,p,m⟩
    exact ⟨_,_,_,P,br k,c.swap k,p,fun i ↦ (m (i+1)).trans (bd k).symm⟩
  obtain ⟨a,E,F,P,blue,c₁,p,m⟩ := pick
  obtain ⟨d,G,J,r,c₂,s,h,l⟩ := c₁.normalizeExternal blue m
  obtain ⟨Q,S,w⟩ := (PartnerTests.checked M).left (SeparationTests.checked M).separated blue p
  exact ⟨a,d,G,J,P,Q,S,blue,r,c₂,s,w,h,l⟩

end RACatalog.S0N2.RA79.PairSamples.Hexagon
