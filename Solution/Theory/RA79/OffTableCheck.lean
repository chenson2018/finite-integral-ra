/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Solution.Theory.RA79.OffRows

/-! # Checking witness deletions in a finite graph of vertex types

The graph gives a bit mask of possible target types for each source type
and label. A deletion records the source and target, the label, and a
product requiring a witness which has no remaining type. -/

@[expose] public section
namespace RACatalog.S0N2.RA79.OffTable

abbrev Graph := ℕ → ℕ → ℕ

def Supports {X : Type*} (M : code.Rep X) (t : X → ℕ) (g : Graph) :=
  ∀ x y, (g (t x) (M.L x y)).testBit (t y) = true

def slot (n i d : ℕ) := n * (5*i+d)

def restrict (n : ℕ) (g : Graph) (f : ℕ) : Graph :=
  fun i d ↦ g i d ^^^ (g i d &&& (f >>> slot n i d))

def remove (n : ℕ) (g : Graph) (f i j d a b : ℕ) :=
  if a < 5 && b < 5 && d < 5 && j < n && code.cyc a (code.conv b) d &&
    (restrict n g f i a &&& restrict n g f j b == 0) then
    f ||| (1 <<< (slot n i d + j))
  else f

-- A record occupies 27 bits. The two types need nine bits each.
def play (n : ℕ) (g : Graph) (f : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => f
  | k+1, u => remove n g (play n g f k (u >>> 27))
      (u &&& 511) ((u >>> 9) &&& 511) ((u >>> 18) &&& 7)
      ((u >>> 21) &&& 7) ((u >>> 24) &&& 7)

variable {X : Type*} {M : code.Rep X} {t : X → ℕ} {g : Graph} {n f : ℕ}

theorem Supports.remove (h : Supports M t (restrict n g f))
    (lt : ∀ x, t x < n) (i j d a b : ℕ) :
    Supports M t (restrict n g (OffTable.remove n g f i j d a b)) := by
  unfold OffTable.remove
  split
  · rename_i ok
    simp only [Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at ok
    obtain ⟨⟨⟨⟨⟨ha,hb⟩,hd⟩,hj⟩,cy⟩,none⟩ := ok
    intro x y
    have diff : slot n (t x) (M.L x y) + t y ≠ slot n i d + j := by
      intro eq
      have hty := lt y
      have le : M.L x y < 5 := M.lt _ _
      have s : 5*t x + M.L x y = 5*i+d := by
        unfold slot at eq
        by_contra ne
        rcases lt_or_gt_of_ne ne with u | u
        · have := Nat.mul_le_mul_left n u
          rw [Nat.mul_succ] at this
          omega
        · have := Nat.mul_le_mul_left n u
          rw [Nat.mul_succ] at this
          omega
      have tx : t x = i := by omega
      have xy : M.L x y = d := by omega
      rw [tx,xy] at eq
      have ty : t y = j := by omega
      rw [← xy] at cy
      obtain ⟨z,xz,zy⟩ := M.wit x y a _ ha (sound.lawful.conv_lt hb) cy
      have yz := M.L_conv sound.lawful z y
      rw [zy,sound.lawful.conv_conv hb] at yz
      have r := h x z
      have s := h y z
      rw [tx,xz] at r
      rw [ty,yz] at s
      have w := congrArg (fun m : ℕ ↦ m.testBit (t z)) none
      simp [r,s] at w
    have old := h x y
    unfold restrict at *
    simp only [Nat.testBit_xor,Nat.testBit_and,Nat.testBit_shiftRight] at old ⊢
    rw [Nat.testBit_or,Nat.testBit_shiftLeft]
    by_cases u : slot n (t x) (M.L x y) + t y ≥ slot n i d + j
    · have pos : 0 < slot n (t x) (M.L x y) + t y - (slot n i d + j) := by omega
      rw [Nat.testBit_lt_two_pow (Nat.one_lt_two_pow (ne_of_gt pos)),Bool.and_false,Bool.or_false]
      exact old
    · simp [u,old]
  · exact h

theorem Supports.play (h : Supports M t (restrict n g f))
    (lt : ∀ x, t x < n) (k u : ℕ) :
    Supports M t (restrict n g (OffTable.play n g f k u)) := by
  induction k generalizing u with
  | zero => exact h
  | succ k ih => exact (ih _).remove lt _ _ _ _ _

theorem Supports.init (h : Supports M t g) (n : ℕ) :
    Supports M t (restrict n g 0) := by
  simpa [restrict,Supports] using h

def expand (n : ℕ) (g : Graph) (p : ℕ) : Graph := fun i d ↦
  [0,1,2,3,4].foldr (fun y m ↦ m |||
    (if code.cyc (i/n) d y then (g (i%n) d &&& g p y) <<< (n*y) else 0)) 0

def lift (n : ℕ) (t : X → ℕ) (M : code.Rep X) (p x : X) := n*M.L p x + t x

theorem lift_lt (lt : ∀ x, t x < n) (M : code.Rep X) (p x : X) :
    lift n t M p x < n*5 := by
  have b : M.L p x < 5 := M.lt _ _
  have := Nat.mul_le_mul_left n b
  rw [Nat.mul_succ] at this
  have := lt x
  unfold lift
  omega

private theorem bit_fold {l : List ℕ} {f : ℕ → ℕ} {y k : ℕ}
    (mem : y ∈ l) (bit : (f y).testBit k = true) :
    (l.foldr (fun z m ↦ m ||| f z) 0).testBit k = true := by
  induction l with
  | nil => contradiction
  | cons a l ih =>
    rw [List.foldr_cons,Nat.testBit_or,Bool.or_eq_true]
    rcases List.mem_cons.mp mem with rfl | u
    · exact .inr bit
    · exact .inl (ih u)

theorem Supports.expand (h : Supports M t g) (lt : ∀ x, t x < n) (p : X) :
    Supports M (lift n t M p) (OffTable.expand n g (t p)) := by
  intro x y
  have htx := lt x
  have hn : 0 < n := by omega
  have a : M.L p y < 5 := M.lt _ _
  unfold OffTable.expand lift
  apply bit_fold (y := M.L p y) (by simp; omega)
  rw [Nat.mul_add_div hn,Nat.div_eq_of_lt htx,Nat.add_zero,M.cyc,ite_eq_left rfl,
    Nat.mul_add_mod,Nat.mod_eq_of_lt htx,Nat.testBit_shiftLeft]
  simp [h x y,h p y]

end RACatalog.S0N2.RA79.OffTable
