/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Solution.Theory.RA79.BlockTest
public import Solution.Theory.RA79.AnchoredAlternation
public import Solution.Theory.RA79.UnsignedEnd

/-!
# One fixed red neighbour for the entire alternating chain

A finite set hits every extreme support. If a fixed anchor cannot
serve an infinite red–blue alternating chain at one end, there are
only finitely many unsigned supports at that end.
-/

@[expose] public section
namespace RACatalog.S0N2.RA79
open Filter Deletion PageCover PageCover.Probe PageCover.Probe.Reciprocal
variable {X : Type*} {M : code.Rep X} {b a : ℕ}

/-- The anchor and the point distinguishing the two colours are fixed
before the test is given. The entire infinite chain uses that anchor. -/
def FixedAnchor (M : code.Rep X) (b : ℕ) :=
  ∃ (p z : X) (a d : ℕ), Red a ∧ Red d ∧ ∀ F : Finset X, ∃ x y : ℕ → X,
    (∀ i, Extreme M F b (x i) ∧ Extreme M F b (y i)) ∧
    (∀ i, M.L p (x i) = a ∧ M.L p (y i) = a ∧ M.L z (x i) = d ∧
      M.L z (y i) = b ∧ M.L (x i) (y i) = b) ∧
    ∀ i j, i < j → M.L (x i) (x j) = b ∧ M.L (x i) (y j) = b ∧
      M.L (y i) (x j) = b ∧ M.L (y i) (y j) = b

namespace UnsignedEnd
open EndColumn (atPoint col)
variable {s t : Probe M}

/-- A set escaping any two blocks cannot lie entirely below a point,
or entirely above it. -/
theorem escapesBlue {F : Finset X}
    (test : ∀ A B, Block M A → Block M B → ∃ x ∈ F, ¬ A x ∧ ¬ B x)
    (k : Blue b) (h : X) : ∃ x ∈ F, M.L x h ≠ b := by
  have block (u : X) : Block M (fun x ↦ Red (M.L x u)) :=
    fun x e ↦ ⟨_,e,fun y f g ↦ comparable M e g rfl f⟩
  obtain ⟨l,hl,lo⟩ := extreme M (.inl rfl) (br k) h F
  obtain ⟨w,hw,wl⟩ := middle M k (show Red (M.L h l) from .inl hl)
  obtain ⟨x,e,xl,xw⟩ := test _ _ (block l) (block w)
  have lx := flip M (br k) ((lo x e).resolve_left xl)
  rw [bd k] at lx
  exact ⟨x,e,fun xh ↦ xw (diagonal M k xh hw wl lx)⟩

theorem hitOfTest {F : Finset X}
    (test : ∀ A B, Block M A → Block M B → ∃ x ∈ F, ¬ A x ∧ ¬ B x)
    (blue : Blue b) {p : Probe M} (f : Far p b) : ∃ x ∈ F, p.support x := by
  classical
  by_contra! miss
  have all : ∀ᶠ i in U X, ∀ x ∈ F, ¬ Red (M.L x (p.val i)) :=
    (eventually_all_finset F).mpr fun x e ↦ Ultrafilter.eventually_not.mpr (miss x e)
  obtain ⟨i,h,g⟩ := (all.and (f F)).exists
  obtain ⟨x,t,n⟩ := escapesBlue test blue (p.val i)
  exact n ((g x t).resolve_left (h x t))

/-- This one finite test works simultaneously at both blue ends. -/
theorem hitSupports (M : code.Rep X) [Nonempty X] :
    ∃ F : Finset X, ∀ b, Blue b → ∀ s : Probe M, Far s b → ∃ x ∈ F, s.support x := by
  classical
  obtain ⟨F,test⟩ := blockTest M
  exact ⟨F,fun _ blue _ f ↦ hitOfTest test blue f⟩

/-- Sharing a red sign at an ordinary point makes that very point an anchor. -/
theorem fixedOfDifference (k : Blue b) (f : Far s b) (g : Far t b)
    (p : X) (r : Red a) (u : col s p = a) (v : col t p = a)
    {z : X} (hz : s.support z) (nz : ¬ t.support z) :
    FixedAnchor M b := by
  obtain ⟨_,l,w⟩ := ((EndColumn.read s z).and hz).exists
  have d : Red (col s z) := l ▸ w
  have e : col t z = b := (EndColumn.values g (atPoint M z)).resolve_left
    (fun red ↦ nz ((EndColumn.read t z).mono fun _ eq ↦ eq.symm ▸ red))
  have miss {i j : Probe M} (pi : col i p = a) (pj : col j p = a) : ¬ Red (i.L j) := by
    intro h
    have bad := (cycle (show Red ((atPoint M p).L i) from (show Red (col i p) by rwa [pi]))
      (show Red ((atPoint M p).L j) from (show Red (col j p) by rwa [pj])) h).1
    change col j p = 3 - col i p at bad
    unfold Red at r
    omega
  refine ⟨p,z,_,_,r,d,fun F ↦ ?_⟩
  let D (x : X) := Extreme M F b x ∧ M.L p x = a
  have many (i : Probe M) (h : Far i b) (pi : col i p = a) :
      ∀ᶠ j in U X, D (i.val j) :=
    (h F).and ((EndColumn.read i p).mono fun _ q ↦ q.trans pi)
  obtain ⟨x,y,m,c,o⟩ := EndColumn.interleaveOn k f g (miss u v) (miss v u) z D
    (many _ f u) (many _ g v)
  rw [e] at c
  exact ⟨x,y,fun i ↦ ⟨(m i).1.1,(m i).2.1⟩,
    fun i ↦ ⟨(m i).1.2,(m i).2.2,c i⟩,o⟩

theorem fixedUnique (k : Blue b) (no : ¬ FixedAnchor M b)
    (f : Far s b) (g : Far t b) (p : X) (r : Red a) (u : col s p = a) (v : col t p = a) :
    s.support = t.support := by
  funext z
  exact propext ⟨fun h ↦ by_contra fun j ↦ no (fixedOfDifference k f g p r u v h j),
    fun h ↦ by_contra fun j ↦ no (fixedOfDifference k g f p r v u h j)⟩

/-- Any finite test hitting every support gives a bound twice its size
on the number of unsigned columns, unless a fixed anchor works. -/
theorem fixedTargets (k : Blue b) (no : ¬ FixedAnchor M b)
    {F : Finset X} (hit : ∀ p : Probe M, Far p b → ∃ x ∈ F, p.support x) :
    ∃ f : (↥F × Fin 2) → Index M b, Function.Surjective f := by
  let f (z : ↥F × Fin 2) : Index M b :=
    if z.2 = 0 then target k (.inl rfl) z.1 else target k (.inr rfl) z.1
  refine ⟨f,fun i ↦ ?_⟩
  obtain ⟨x,h,e⟩ := hit (pick i) (far i)
  obtain ⟨_,r,v⟩ := (e.and (EndColumn.read (pick i) x)).exists
  have eq {a : ℕ} (ra : Red a) (u : col (pick i) x = a) :
      target (M := M) k ra x = i := by
    obtain ⟨q,g,l,m⟩ := targetRealized (M := M) k ra x
    exact Subtype.ext (l.symm.trans ((fixedUnique k no g (far i) x ra m u).trans (picked i)))
  rcases r with j|j
  · exact ⟨(⟨x,h⟩,0),eq (.inl rfl) (v.symm.trans j)⟩
  · exact ⟨(⟨x,h⟩,1),eq (.inr rfl) (v.symm.trans j)⟩

theorem finiteOfNoFixed [Nonempty X] (k : Blue b) (no : ¬ FixedAnchor M b) :
    Finite (Index M b) := by
  obtain ⟨_,hit⟩ := hitSupports M
  obtain ⟨f,sur⟩ := fixedTargets k no (hit b k)
  exact Finite.of_surjective f sur

end UnsignedEnd
end RACatalog.S0N2.RA79
