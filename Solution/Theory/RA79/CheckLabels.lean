/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Solution.Theory.RA79.Separator

/-!
# The four labels in the finite checks

The order is positive red, negative red, forward blue, reverse blue.
The checker uses signed integers 1, -1, 2, -2 in that order.
All three arguments of `legal` refer to edges xy, yz, xz.
-/

@[expose] public section
namespace RACatalog.S0N2.RA79.Checks

abbrev Label := Fin 4

def signed (d : Label) : ℤ := match d.val with
  | 0 => 1
  | 1 => -1
  | 2 => 2
  | _ => -2

def atom (d : Label) : ℕ := d.val + 1

def rev (d : Label) : Label := match d.val with
  | 0 => 1
  | 1 => 0
  | 2 => 3
  | _ => 2

def legal (a b c : Label) : Bool :=
  if (signed a).natAbs == 1 && (signed b).natAbs == 1 && (signed c).natAbs == 1 then
    signed a == signed b && signed a == -signed c
  else if (signed a).natAbs == 2 && (signed b).natAbs == 2 && (signed c).natAbs == 2 then
    signed a != signed b || signed a == signed c
  else true

theorem table : ∀ a b c : Label, code.cyc (atom a) (atom b) (atom c) = legal a b c := by
  decide +kernel

theorem converse : ∀ d : Label, code.conv (atom d) = atom (rev d) ∧
    signed (rev d) = -signed d := by
  decide +kernel

theorem bound (d : Label) : atom d < code.k := Nat.succ_lt_succ d.isLt

variable {X : Type*} (M : code.Rep X) {x y z : X} {a b c : Label}

theorem label_of_ne (h : x ≠ y) : ∃ d, M.L x y = atom d := by
  have p := M.lt x y
  change M.L x y < 5 at p
  have q := mt (M.eq_zero_iff x y).mp h
  exact ⟨⟨M.L x y - 1, by omega⟩, by unfold atom; dsimp; omega⟩

theorem reverse (h : M.L x y = atom a) : M.L y x = atom (rev a) := by
  rw [M.L_conv sound.lawful x y, h, (converse a).1]

theorem triangle (p : M.L x y = atom a) (q : M.L y z = atom b)
    (r : M.L x z = atom c) : legal a b c = true := by
  have h := M.cyc x z y
  rwa [p, q, r, table] at h

theorem witness_iff (p : M.L x y = atom a) :
    (∃ z, M.L x z = atom c ∧ M.L y z = atom b) ↔ legal a b c = true := by
  constructor
  · rintro ⟨z, h, k⟩
    exact triangle M p k h
  intro t
  rw [← table] at t
  have u := sound.lawful.cyc_right (bound a) (bound b) (bound c) t
  rw [(converse b).1] at u
  obtain ⟨z,h,k⟩ := M.wit x y _ _ (bound c) (bound (rev b)) (p.symm ▸ u)
  have w := reverse M k
  have v : ∀ d, rev (rev d) = d := by decide +kernel
  rw [v] at w
  exact ⟨z, h, w⟩

end RACatalog.S0N2.RA79.Checks
