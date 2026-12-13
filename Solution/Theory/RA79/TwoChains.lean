/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Solution.Theory.RA79.CutSigns

/-! # The width two case of Dilworth's theorem for return cuts -/

@[expose] public section
namespace RACatalog.S0N2.RA79.IndependentCut
open Filter

variable {α : Type*} [PartialOrder α]

def Cross (a b : α) := ¬ a ≤ b ∧ ¬ b ≤ a

theorem Cross.swap {a b : α} (h : Cross a b) : Cross b a := h.symm

def Narrow (α : Type*) [PartialOrder α] :=
  ∀ a b c : α, Cross a b → Cross a c → Cross b c → False

/-- Remove a minimal element a. Its incomparable neighbours form a
chain. Any neighbour of this chain outside it other than a must be
incomparable with the chain's greatest element. -/
theorem Narrow.finite (w : Narrow α) (F : Finset α) :
    ∃ c : α → Bool, ∀ x ∈ F, ∀ y ∈ F, Cross x y → c x ≠ c y := by
  classical
  induction F using Finset.strongInductionOn with
  | _ F ih =>
  by_cases ne : F.Nonempty
  · obtain ⟨a,ha,m⟩ := F.exists_minimal ne
    obtain ⟨c,good⟩ := ih _ (Finset.erase_ssubset ha)
    let E := F.filter (Cross a)
    by_cases any : E.Nonempty
    · obtain ⟨d,hd,top⟩ := E.exists_maximal any
      obtain ⟨fd,ad⟩ := Finset.mem_filter.mp hd
      have da : d ≠ a := fun e ↦ ad.1 (le_of_eq e.symm)
      let f (x) := if x = a then !(c d) else if Cross a x then c d else c x
      have edge {x y} (hx : x ∈ F) (hy : y ∈ F) (ax : Cross a x)
          (xy : Cross x y) : f x ≠ f y := by
        have xa : x ≠ a := fun e ↦ ax.1 (le_of_eq e.symm)
        have miss : ¬ Cross a y := fun ay ↦ w a x y ax ay xy
        by_cases ya : y = a
        · simp [f,xa,ax,ya]
        have ay : a ≤ y := by_contra fun n ↦ miss ⟨n,fun l ↦ n (m hy l)⟩
        have xd : x ≤ d := by_contra fun n ↦ w a x d ax ad
          ⟨n,fun l ↦ n (top (Finset.mem_filter.mpr ⟨hx,ax⟩) l)⟩
        have dy : Cross d y := ⟨fun l ↦ xy.1 (xd.trans l),fun l ↦ ad.1 (ay.trans l)⟩
        simpa [f,xa,ax,ya,miss] using
          good d (Finset.mem_erase.mpr ⟨da,fd⟩) y (Finset.mem_erase.mpr ⟨ya,hy⟩) dy
      refine ⟨f,fun x hx y hy xy ↦ ?_⟩
      by_cases ax : Cross a x
      · exact edge hx hy ax xy
      by_cases ay : Cross a y
      · exact Ne.symm (edge hy hx ay xy.swap)
      have xa : x ≠ a := fun e ↦ ay (e ▸ xy)
      have ya : y ≠ a := fun e ↦ ax (e ▸ xy.swap)
      simpa [f,xa,ax,ya,ay] using
        good x (Finset.mem_erase.mpr ⟨xa,hx⟩) y (Finset.mem_erase.mpr ⟨ya,hy⟩) xy
    refine ⟨c,fun x hx y hy xy ↦ ?_⟩
    have xa : x ≠ a := fun e ↦ any ⟨y,Finset.mem_filter.mpr ⟨hy,e ▸ xy⟩⟩
    have ya : y ≠ a := fun e ↦ any ⟨x,Finset.mem_filter.mpr ⟨hx,e ▸ xy.swap⟩⟩
    exact good x (Finset.mem_erase.mpr ⟨xa,hx⟩) y (Finset.mem_erase.mpr ⟨ya,hy⟩) xy
  exact ⟨fun _ ↦ true,fun x i ↦ (ne ⟨x,i⟩).elim⟩

theorem Narrow.chains (w : Narrow α) :
    ∃ c : α → Bool, ∀ x y, c x = c y → x ≤ y ∨ y ≤ x := by
  classical
  choose f m using w.finite
  let U := Ultrafilter.of (atTop : Filter (Finset α))
  let u : Filter (Finset α) := U
  have : u.NeBot := inferInstanceAs (U : Filter (Finset α)).NeBot
  have get (x : α) : ∃ i, ∀ᶠ F in u, f F x = i :=
    Ultrafilter.eventually_exists_iff.mp (Eventually.of_forall fun F ↦ ⟨f F x,rfl⟩)
  choose c e using get
  refine ⟨c,fun x y eq ↦ ?_⟩
  have large : ∀ᶠ F in u, ({x,y} : Finset α) ⊆ F :=
    (eventually_ge_atTop _).filter_mono (Ultrafilter.of_le _)
  obtain ⟨F,h,a,b⟩ := (large.and ((e x).and (e y))).exists
  exact or_iff_not_imp_left.mpr fun n ↦ by_contra fun t ↦
    m F _ (h (by simp)) _ (h (by simp)) ⟨n,t⟩ (a.trans (eq.trans b.symm))

end RACatalog.S0N2.RA79.IndependentCut
