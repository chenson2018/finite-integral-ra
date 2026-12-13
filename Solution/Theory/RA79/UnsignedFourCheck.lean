/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Solution.Theory.RA79.UnsignedFour

/-! # Checking exclusions of marked profiles

At each step, require one label to a generic profile. For every possible mark
at the other endpoint, either a triangle fails, that endpoint is already
excluded, or a specified product has no possible witness. For the product test
we filter the two sides separately before checking the full witness row.
-/

@[expose] public section
namespace RACatalog.S0N2.RA79.UnsignedEnd.Four
open PageCover.Probe

abbrev Step := Row × Mark × Fin 8 × Fin 5 × List (Mark × Fin 5 × Fin 5)

namespace Check

def colors (x : Row) (e : E) : List (Fin 5) :=
  [1,2,3,4].filter (allowed x e)

def marks (x : Row) (e f : E) : List Mark :=
  if e = f then (colors x e).map fun d ↦ (d,d)
  else (colors x e).flatMap fun a ↦ (colors x f).map fun b ↦ (a,b)

def sides : List Side :=
  [0,1,2,3].flatMap fun i ↦ [0,1,2,3].map fun j ↦ (i,j)

def choices (g : Array4) (low : Bool) (x y : Side) (a b : Fin 5) : List Side :=
  sides.filter fun z ↦
    onSide x z a && onSide y z b &&
    (if low then arrow z (g (lo z.1)).2 && arrow (g (lo z.2)).2 z
     else arrow z (g (hi z.1)).1 && arrow (g (hi z.2)).1 z)

def productFails (g : Array4) (e f : E) (past : List (Row × Mark)) (x y : Row) (r s : Mark)
    (c a b : Fin 5) : Bool :=
  a != 0 && b != 0 && tri5 c b a &&
  (choices g false x.1 y.1 a b).all fun u ↦
    (choices g true x.2 y.2 a b).all fun v ↦
      !(fits g (u,v)) || (marks (u,v) e f).all fun t ↦
        !(ok a r t) || !(ok b s t) || past.contains ((u,v),t)

def step (g : Array4) (e f : E) (past : List (Row × Mark)) (p : Step) : Bool :=
  let (x,r,k,c,tests) := p
  let y := g k
  req x k c && (marks y e f).all fun s ↦
    !(ok c r s) || past.contains (y,s) || tests.any fun (u,a,b) ↦
      u == s && productFails g e f past x y r s c a b

def steps (g : Array4) (e f : E) (root : Fin 8) (past : List (Row × Mark)) :
    List Step → Bool
  | [] => (marks (g root) e f).all fun d ↦ past.contains (g root,d)
  | p::ps => step g e f past p && steps g e f root ((p.1,p.2.1)::past) ps

def verify (g : Array4) (e f : E) (root : Fin 8) (ps : List Step) : Bool :=
  mixed g e && mixed g f && steps g e f root [] ps

variable {g : Array4} {e f : E} {x y z : Row} {a b c : Fin 5} {r s t : Mark}
  {past : List (Row × Mark)}

private theorem mem_colors (h : allowed x e a = true) : a ∈ colors x e := by
  have nz : a ≠ 0 := by
    rintro rfl
    simp [allowed] at h
  exact List.mem_filter.mpr ⟨(by decide +kernel :
    ∀ i : Fin 5, i ≠ 0 → i ∈ [1,2,3,4]) a nz, h⟩

private theorem mem_marks (h : allowedMark x e f r = true) : r ∈ marks x e f := by
  rcases r with ⟨u,v⟩
  simp only [allowedMark, Bool.and_eq_true, Bool.or_eq_true, bne_iff_ne, beq_iff_eq] at h
  unfold marks
  split
  · rename_i eq
    obtain rfl := h.2.resolve_left (not_not.mpr eq)
    exact List.mem_map.mpr ⟨_,mem_colors h.1.1,rfl⟩
  exact List.mem_flatMap.mpr ⟨_,mem_colors h.1.1,List.mem_map.mpr ⟨_,mem_colors h.1.2,rfl⟩⟩

private theorem mem_choices (p : fits g z = true)
    (ax : onRow x z a = true) (byz : onRow y z b = true) :
    z.1 ∈ choices g false x.1 y.1 a b ∧ z.2 ∈ choices g true x.2 y.2 a b := by
  have all : ∀ u : Side, u ∈ sides := by decide +kernel
  simp only [fits, onRow, Bool.and_eq_true] at p ax byz
  exact ⟨List.mem_filter.mpr ⟨all _,Bool.and_eq_true_iff.mpr
    ⟨Bool.and_eq_true_iff.mpr ⟨ax.1,byz.1⟩,Bool.and_eq_true_iff.mpr
      ⟨p.1.1.1.1,p.1.1.2.1⟩⟩⟩,List.mem_filter.mpr ⟨all _,Bool.and_eq_true_iff.mpr
    ⟨Bool.and_eq_true_iff.mpr ⟨ax.2,byz.2⟩,Bool.and_eq_true_iff.mpr
      ⟨p.1.2.2,p.2.2⟩⟩⟩⟩

variable {live : Row → Mark → Prop}

private theorem blocked (h : productFails g e f past x y r s c a b = true)
    (real : ∀ z t, live z t → allowedMark z e f t = true ∧ fits g z = true)
    (wit : a ≠ 0 → b ≠ 0 → tri5 c b a = true →
      ∃ z t, live z t ∧ onRow x z a = true ∧ onRow y z b = true ∧
        ok a r t = true ∧ ok b s t = true) :
    ∃ z t, live z t ∧ (z,t) ∈ past := by
  simp only [productFails, Bool.and_eq_true, bne_iff_ne] at h
  obtain ⟨z,t,hz,ax,byz,at',bt⟩ := wit h.1.1.1 h.1.1.2 h.1.2
  obtain ⟨ht,fit⟩ := real z t hz
  obtain ⟨u,v⟩ := mem_choices fit ax byz
  have test := List.all_eq_true.mp (List.all_eq_true.mp h.2 _ u) _ v
  simp only [fit, Bool.not_true, Bool.false_or] at test
  have mem := List.all_eq_true.mp test _ (mem_marks ht)
  exact ⟨z,t,hz,by simpa [at',bt] using mem⟩

private theorem impossible {root : Fin 8} {ps : List Step}
    (real : ∀ z t, live z t → allowedMark z e f t = true ∧ fits g z = true)
    (start : ∃ r, live (g root) r)
    (edge : ∀ x r, live x r → ∀ k c, req x k c = true →
        ∃ s, live (g k) s ∧ ok c r s = true ∧
          ∀ a b : Fin 5, a ≠ 0 → b ≠ 0 → tri5 c b a = true →
            ∃ z t, live z t ∧ onRow x z a = true ∧ onRow (g k) z b = true ∧
              ok a r t = true ∧ ok b s t = true)
    (excluded : ∀ z t, live z t → (z,t) ∉ past)
    (cert : steps g e f root past ps = true) : False := by
  induction ps generalizing past with
  | nil =>
    obtain ⟨r,hr⟩ := start
    rw [steps] at cert
    exact excluded _ _ hr (List.contains_iff_mem.mp
      (List.all_eq_true.mp cert _ (mem_marks (real _ _ hr).1)))
  | cons p ps ih =>
    obtain ⟨x,r,k,c,tests⟩ := p
    rw [steps, Bool.and_eq_true] at cert
    apply ih _ cert.2
    intro z t hz mem
    rcases List.mem_cons.mp mem with eq | old
    · obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
      have h := cert.1
      simp only [step, Bool.and_eq_true] at h
      obtain ⟨s,hs,oks,wit⟩ := edge _ _ hz k c h.1
      have test := List.all_eq_true.mp h.2 _ (mem_marks (real _ _ hs).1)
      simp only [oks, Bool.not_true, Bool.false_or, Bool.or_eq_true,
        List.contains_iff_mem, List.any_eq_true] at test
      rcases test with old | ⟨⟨_,a,b⟩,_,pr⟩
      · exact excluded _ _ hs old
      obtain ⟨u,v,hu,mem⟩ := blocked (Bool.and_eq_true_iff.mp pr).2 real (wit a b)
      exact excluded _ _ hu mem
    exact excluded _ _ hz old

theorem reject (g : Array4) (e f : E) (root : Fin 8) (ps : List Step)
    (h : verify g e f root ps = true) : ¬ Feasible g := by
  intro okg
  rw [verify, Bool.and_eq_true, Bool.and_eq_true] at h
  obtain ⟨live,start,real,edge⟩ := okg e f h.1.1 h.1.2
  exact impossible real (start root) edge (by simp) h.2

end Check
end RACatalog.S0N2.RA79.UnsignedEnd.Four
