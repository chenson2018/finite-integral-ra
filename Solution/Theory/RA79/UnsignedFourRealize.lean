/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Solution.Theory.RA79.UnsignedFourRows

/-! # Realizing the four-support feasibility conditions at ordinary points -/

@[expose] public section
namespace RACatalog.S0N2.RA79.UnsignedEnd.Four
open Filter Deletion PageCover PageCover.Probe PageCover.Probe.Reciprocal
open EndColumn (atPoint paint triangle returnProbe read values)
variable {X : Type*} {M : code.Rep X} {b : ℕ} {x y : X}

private theorem atLabel (M : code.Rep X) (x y : X) :
    (atPoint M x).L (atPoint M y) = M.L x y := by
  obtain ⟨_,g⟩ := (labels (atPoint M x) (atPoint M y)).exists
  exact g.exists.choose_spec.symm

private theorem sideAt (k : Blue b) [Finite (Index M b)] (u : Fin 4 ≃ Index M b)
    (p : Probe M) :
    ∀ᶠ j in U X, side k u (atPoint M (p.val j)) = side k u p := by
  apply ((aim_eq k (.inl rfl) p).and (aim_eq k (.inr rfl) p)).mono
  rintro j ⟨a,c⟩
  exact Prod.ext (congrArg u.symm ((aimPoint k (.inl rfl) _).trans a))
    (congrArg u.symm ((aimPoint k (.inr rfl) _).trans c))

private theorem hitsRed (k : Blue b) (n : ¬ Interleaving M b)
    [Finite (Index M b)] (u : Fin 4 ≃ Index M b) (p : Probe M) (i : Fin 4) :
    hits (side k u p) i = true ↔ Red (p.L (pick (u i))) := by
  rw [red_iff k n (far _) p,picked]
  simp only [hits,side,Bool.or_eq_true,beq_iff_eq,u.symm_apply_eq]
  exact or_congr Subtype.ext_iff Subtype.ext_iff

private theorem edgeSide (k : Blue b) [Finite (Index M b)] (u : Fin 4 ≃ Index M b)
    {c : Fin 5} (e : M.L x y = c.val) :
    onSide (side k u (atPoint M x)) (side k u (atPoint M y)) c = true := by
  have red {p q : Probe M} (a : p.L q = 1) :
      arrow (side k u p) (side k u q) = true := by
    simp only [arrow,side,Bool.and_eq_true,bne_iff_ne]
    exact ⟨⟨u.symm.injective.ne (aimNe k (.inl rfl) (.inl rfl) a),
      u.symm.injective.ne (aimNeRev k (.inl rfl) (.inr rfl) a).symm⟩,
      u.symm.injective.ne (aimNe k (.inl rfl) (.inr rfl) a)⟩
  unfold onSide
  split
  · subst c
    exact red ((atLabel _ _ _).trans e)
  split
  · subst c
    exact red ((atLabel _ _ _).trans (rev (.inr rfl) e))
  rfl

private def need (p : Side) (i : Fin 4) (d c : Fin 5) : Bool :=
  if c = 1 then p.1 == i else if c = 2 then p.2 == i else c == d && !(hits p i)

private theorem reqHi (z : Row) (i : Fin 4) (c : Fin 5) :
    req z (hi i) c = need z.1 i 3 c := by
  have e : (⟨i.val % 4,Nat.mod_lt _ (by decide)⟩ : Fin 4) = i :=
    Fin.ext (Nat.mod_eq_of_lt i.isLt)
  simp only [req,hi,i.isLt,↓reduceIte,e,need]

private theorem reqLo (z : Row) (i : Fin 4) (c : Fin 5) :
    req z (lo i) c = need z.2 i 4 c := by
  have e : (⟨(4 + i.val) % 4,Nat.mod_lt _ (by decide)⟩ : Fin 4) = i :=
    Fin.ext (by dsimp; omega)
  simp only [req,lo,show ¬ 4 + i.val < 4 by omega,↓reduceIte,e,need]

/-- For a required red sign choose a representative realizing it, even when
the two targets coincide. For a blue requirement any representative works. -/
private theorem needed (k : Blue b) (n : ¬ Interleaving M b) [Finite (Index M b)]
    (u : Fin 4 ≃ Index M b) (x : X) (i : Fin 4) {d c : Fin 5} (db : d.val = b)
    (a : need (side k u (atPoint M x)) i d c = true) :
    ∃ p : Probe M, Far p b ∧ p.support = (u i).val ∧ (atPoint M x).L p = c.val := by
  have sign {v : ℕ} (r : Red v) (h : u.symm (aim k r (atPoint M x)) = i) :
      ∃ p : Probe M, Far p b ∧ p.support = (u i).val ∧ (atPoint M x).L p = v := by
    rw [aimPoint] at h
    rw [← u.symm_apply_eq.mp h]
    exact targetRealized k r x
  unfold need at a
  split at a
  · subst c
    exact sign (.inl rfl) (eq_of_beq a)
  split at a
  · subst c
    exact sign (.inr rfl) (eq_of_beq a)
  simp only [Bool.and_eq_true,beq_iff_eq,Bool.not_eq_true'] at a
  refine ⟨pick (u i),far _,picked _,?_⟩
  rw [a.1,db]
  exact (values (far _) _).resolve_left fun h ↦
    Bool.eq_false_iff.mp a.2 ((hitsRed k n u _ _).mpr h)

private theorem splitIndex : ∀ j : Fin 8, (∃ i, j = hi i) ∨ ∃ i, j = lo i := by decide +kernel

private theorem witness {a b c : Fin 5} (e : M.L x y = c.val) (v : tri5 c b a = true) :
    ∃ z, M.L x z = a.val ∧ M.L y z = b.val := by
  have law : ∀ i j k : Fin 5, tri5 k j i = true →
      code.cyc i (code.conv j) k = true := by decide +kernel
  obtain ⟨z,u,f⟩ := M.wit x y a (code.conv b) a.isLt (sound.lawful.conv_lt b.isLt)
    (by rw [e]; exact law a b c v)
  exact ⟨z,u,by rw [M.L_conv sound.lawful z y,f,sound.lawful.conv_conv b.isLt]⟩

private theorem markTriangle {c : Fin 5} (e : M.L x y = c.val) (w : Probe M) :
    tri5 c (paint 1 (atPoint M y) w) (paint 1 (atPoint M x) w) = true := by
  have a := triangle (.inl rfl) (atPoint M x) (atPoint M y) w
  have law : ∀ i : Fin 5, MissedTable.orient 1 3 i = i := by decide +kernel
  have eq : paint 1 (atPoint M x) (atPoint M y) = c := by
    rw [paint,atLabel,e,law]
  rwa [eq] at a

variable [Finite (Index M 3)] [Finite (Index M 4)]
  (s : Fin 4 ≃ Index M 3) (t : Fin 4 ≃ Index M 4)

private theorem rowAt (p : Probe M) :
    ∀ᶠ j in U X, row s t (atPoint M (p.val j)) = row s t p :=
  ((sideAt (.inl rfl) s p).and (sideAt (.inr rfl) t p)).mono fun _ h ↦
    Prod.ext h.1 h.2

private theorem edgeRow {c : Fin 5} (e : M.L x y = c.val) :
    onRow (row s t (atPoint M x)) (row s t (atPoint M y)) c = true := by
  rw [onRow,Bool.and_eq_true]
  exact ⟨edgeSide (.inl rfl) s e,edgeSide (.inr rfl) t e⟩

private theorem genericRow (j : Fin 8) :
    ∃ y, row s t (atPoint M y) = arr s t j := by
  rcases splitIndex j with ⟨i,rfl⟩|⟨i,rfl⟩
  · rw [arrHi]
    obtain ⟨_,e⟩ := (rowAt s t (pick (s i))).exists
    exact ⟨_,e⟩
  rw [arrLo]
  obtain ⟨_,e⟩ := (rowAt s t (pick (t i))).exists
  exact ⟨_,e⟩

variable (h : ¬ Interleaving M 3) (l : ¬ Interleaving M 4)
include h l

private theorem required (x : X) (j : Fin 8) (c : Fin 5)
    (a : req (row s t (atPoint M x)) j c = true) :
    ∃ y, row s t (atPoint M y) = arr s t j ∧ M.L x y = c.val := by
  have take {b : ℕ} (k : Blue b) (n : ¬ Interleaving M b) (i : Index M b) (p : Probe M)
      (f : Far p b) (g : p.support = i.val) (e : (atPoint M x).L p = c.val) :
      ∃ y, row s t (atPoint M y) = row s t (pick i) ∧ M.L x y = c.val := by
    obtain ⟨_,u,v⟩ := ((rowAt s t p).and (read p x)).exists
    refine ⟨_,u.trans ?_,v.trans e⟩
    have both {d : ℕ} (r : Blue d) (m : ¬ Interleaving M d) [Finite (Index M d)]
        (w : Fin 4 ≃ Index M d) : side r w p = side r w (pick i) :=
      Prod.ext (congrArg w.symm (aimInvariant k n r m (.inl rfl) f i g))
        (congrArg w.symm (aimInvariant k n r m (.inr rfl) f i g))
    exact Prod.ext (both (.inl rfl) h s) (both (.inr rfl) l t)
  rcases splitIndex j with ⟨i,rfl⟩|⟨i,rfl⟩
  · rw [reqHi] at a
    rw [arrHi]
    obtain ⟨p,f,g,e⟩ := needed (.inl rfl) h s x i (d := 3) (c := c) rfl a
    exact take (.inl rfl) h _ p f g e
  rw [reqLo] at a
  rw [arrLo]
  obtain ⟨p,f,g,e⟩ := needed (.inr rfl) l t x i (d := 4) (c := c) rfl a
  exact take (.inr rfl) l _ p f g e

private theorem fitsAt (x : X) : fits (arr s t) (row s t (atPoint M x)) = true := by
  let z := row s t (atPoint M x)
  have test (j : Fin 8) (c : Fin 5) (a : req z j c = true) :
      onRow z (arr s t j) c = true := by
    obtain ⟨y,g,e⟩ := required s t h l x j c a
    rw [← g]
    exact edgeRow s t e
  simp only [fits,Bool.and_eq_true]
  exact ⟨⟨⟨test _ _ (by simp [reqHi,need,z]),test _ _ (by simp [reqHi,need,z])⟩,
    test _ _ (by simp [reqLo,need,z])⟩,test _ _ (by simp [reqLo,need,z])⟩

private theorem returnMark (e : E) (m : mixed (arr s t) e = true) :
    ∃ w : Probe M, ∀ p, allowed (row s t p) e (paint 1 p w) = true := by
  let u := pick (s e.1)
  let v := pick (t e.2)
  have edge : Red (u.L v) ∨ Red (v.L u) := by
    rw [mixed,arrHi,arrLo,Bool.or_eq_true] at m
    exact m.imp (hitsRed (.inr rfl) l t u _).mp (hitsRed (.inl rfl) h s v _).mp
  obtain ⟨w,nz,first,last⟩ :=
    returnProbe (.inl rfl) u v (far _) (far _) edge
  refine ⟨w,fun p ↦ ?_⟩
  have high (eq : paint 1 p w = 4) : hits (row s t p).1 e.1 = true := by
    apply (hitsRed (.inl rfl) h s p _).mpr
    apply (values (far (s e.1)) p).resolve_right
    intro blue
    have a := first p
    rw [eq,show paint 1 p u = 3 from congrArg (MissedTable.orient 1 3) blue] at a
    contradiction
  have low (eq : paint 1 p w = 3) : hits (row s t p).2 e.2 = true := by
    apply (hitsRed (.inr rfl) l t p _).mpr
    apply (values (far (t e.2)) p).resolve_right
    intro blue
    have a := last p
    rw [eq,show paint 1 p v = 4 from congrArg (MissedTable.orient 1 3) blue] at a
    contradiction
  simp only [allowed,Bool.and_eq_true,Bool.or_eq_true,bne_iff_ne]
  exact ⟨⟨nz p,or_iff_not_imp_left.mpr (fun a ↦ low (not_not.mp a))⟩,
    or_iff_not_imp_left.mpr (fun a ↦ high (not_not.mp a))⟩

omit h l

/-- The live pairs are exactly those realized at points. For each required
edge, keep its endpoint fixed while choosing all triangular witnesses. -/
theorem feasible (h : ¬ Interleaving M 3) (l : ¬ Interleaving M 4)
    (s : Fin 4 ≃ Index M 3) (t : Fin 4 ≃ Index M 4) : Feasible (arr s t) := by
  intro e f me mf
  choose W good using returnMark s t h l
  let R (x : X) := row s t (atPoint M x)
  let A (x : X) : Mark := (paint 1 (atPoint M x) (W e me),paint 1 (atPoint M x) (W f mf))
  let live (z : Row) (a : Mark) := ∃ x, R x = z ∧ A x = a
  have legal {x y : X} {c : Fin 5} (a : M.L x y = c.val) : ok c (A x) (A y) = true := by
    rw [ok,Bool.and_eq_true]
    exact ⟨markTriangle a (W e me),markTriangle a (W f mf)⟩
  refine ⟨live,fun j ↦ ?_,?_,?_⟩
  · obtain ⟨y,v⟩ := genericRow s t j
    exact ⟨_,y,v,rfl⟩
  · rintro _ _ ⟨x,rfl,rfl⟩
    refine ⟨?_,fitsAt s t h l x⟩
    simp only [allowedMark,Bool.and_eq_true,Bool.or_eq_true,bne_iff_ne,beq_iff_eq]
    refine ⟨⟨good e me _,good f mf _⟩,?_⟩
    by_cases same : e = f
    · subst f
      exact .inr rfl
    exact .inl same
  rintro _ _ ⟨x,rfl,rfl⟩ j c a
  obtain ⟨y,g,xy⟩ := required s t h l x j c a
  refine ⟨A y,⟨y,g,rfl⟩,legal xy,fun a b _ _ tr ↦ ?_⟩
  obtain ⟨z,xz,yz⟩ := witness xy tr
  rw [← g]
  exact ⟨R z,A z,⟨z,rfl,rfl⟩,edgeRow s t xz,edgeRow s t yz,legal xz,legal yz⟩

end RACatalog.S0N2.RA79.UnsignedEnd.Four
