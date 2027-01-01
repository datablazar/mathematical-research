module
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp

@[expose] public section

/-! The geometry and the fractional orientation in the three-column reduction. -/
namespace BlueSkies.Triangle

def split (a b L : ℝ) := max 0 (max (a-L) (a+b-2*L))

/-- At the second vertex of edge a we must pay the unsplit remainder
of a and the initial part of b. No integrality assumption is used. -/
theorem vertex {a b c L : ℝ} (hL : 0 ≤ L) (ha : 0 ≤ a)
    (hb : b ≤ 2*L) (ht : a+b+c ≤ 3*L) :
    0 ≤ split a b L ∧ split a b L ≤ a ∧ a - split a b L + split b c L ≤ L := by
  simp only [split, max_def]
  grind

/-- Simultaneous feasibility of all three capacities is equivalent to the
four bounds on the probabilities of conflict. -/
theorem orientation {a b c L : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    (a ≤ 2*L ∧ b ≤ 2*L ∧ c ≤ 2*L ∧ a+b+c ≤ 3*L) ↔
    ∃ x y z : ℝ, (0 ≤ x ∧ x ≤ a) ∧ (0 ≤ y ∧ y ≤ b) ∧ (0 ≤ z ∧ z ≤ c) ∧
      a-x+y ≤ L ∧ b-y+z ≤ L ∧ c-z+x ≤ L := by
  constructor
  · rintro ⟨A,B,C,t⟩
    have hp : 0 ≤ L := by linarith
    obtain ⟨xl,xu,u⟩ := vertex hp ha B t
    obtain ⟨yl,yu,v⟩ := vertex hp hb C (show b+c+a ≤ 3*L by linarith)
    obtain ⟨zl,zu,w⟩ := vertex hp hc A (show c+a+b ≤ 3*L by linarith)
    exact ⟨_,_,_,⟨xl,xu⟩,⟨yl,yu⟩,⟨zl,zu⟩,u,v,w⟩
  · rintro ⟨x,y,z,⟨xl,xu⟩,⟨yl,yu⟩,⟨zl,zu⟩,u,v,w⟩
    exact ⟨by linarith,by linarith,by linarith,by linarith⟩

theorem project_one {a t s : ℝ} (ht : 1 ≤ t) (hs : 0 ≤ s) :
    0 ≤ max a 0 / t ∧ (s < max a 0 / t → s < a) := by
  have h : 0 < t := by linarith
  refine ⟨div_nonneg (le_max_right _ _) h.le,?_⟩
  intro hd
  have h' : s < max a 0 := (le_mul_of_one_le_right hs ht).trans_lt ((lt_div_iff₀ h).mp hd)
  exact (lt_max_iff.mp h').resolve_right (not_lt.mpr hs)

/-- The positive-part projection cannot introduce a strict violation of
any nonnegative slack. It applies even to arbitrarily signed differences. -/
theorem project {a b c : ℝ} (h : a+b+c = 1) :
    ∃ x y z : ℝ, 0 ≤ x ∧ 0 ≤ y ∧ 0 ≤ z ∧ x+y+z = 1 ∧
      ∀ s : ℝ, 0 ≤ s → (s < x → s < a) ∧ (s < y → s < b) ∧ (s < z → s < c) := by
  let t := max a 0 + max b 0 + max c 0
  have ht : 1 ≤ t := by
    unfold t
    linarith [le_max_left a 0, le_max_left b 0, le_max_left c 0]
  refine ⟨max a 0 / t, max b 0 / t, max c 0 / t, (project_one ht le_rfl).1,
    (project_one ht le_rfl).1, (project_one ht le_rfl).1, ?_,?_⟩
  · rw [← add_div, ← add_div]
    exact div_self (show t ≠ 0 by linarith)
  · exact fun _ hs => ⟨(project_one ht hs).2,(project_one ht hs).2,(project_one ht hs).2⟩

theorem single_conflict {x y z s t : ℝ} (h : x+y+z = 1) (hz : 0 ≤ z)
    (hst : 1 ≤ s+t) (hx : s < x) : y ≤ t := by linarith

/-- Pair tests and cyclic consistency imply the separation of slacks. -/
theorem slack {a b c s t u : ℝ} (h : s+t+u = 1+a+b+c)
    (h1 : s ≤ a+b) (h2 : t ≤ b+c) (h3 : u ≤ c+a) :
    1+b ≤ s+t ∧ 1+c ≤ t+u ∧ 1+a ≤ u+s := by
  exact ⟨by linarith,by linarith,by linarith⟩

/-- A three-cycle may be closed precisely under the stated end inequalities. -/
theorem close {a b c A B C : ℝ} (ha : a ≤ A) (hb : b ≤ B) (hc : c ≤ C) :
    (a+b+c ≤ 0 ∧ 0 ≤ A+B+C) ↔
    ∃ x y z : ℝ, a ≤ x ∧ x ≤ A ∧ b ≤ y ∧ y ≤ B ∧ c ≤ z ∧ z ≤ C ∧ x+y+z = 0 := by
  constructor
  · rintro ⟨h₁,h₂⟩
    let x := max a (-B-C)
    let y := max b (-x-C)
    refine ⟨x,y,-x-y,?_⟩
    simp only [y,x,max_def]
    grind
  · rintro ⟨x,y,z,ha',hA,hb',hB,hc',hC,h⟩
    exact ⟨by linarith,by linarith⟩

end BlueSkies.Triangle
