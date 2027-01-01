import CommonDegree

/-! Structural assertions about one group of added records. Each column
has nonconstant fixed rows and rational bounds. The choices are real.
The group is explicit so even a rectangle with two zero widths is allowed. -/
noncomputable section
namespace PearsonSupport
open PearsonFace
variable {T : Type}

def Shared (D : Intervals T) (A : Finset T) : Prop :=
  ∀ i ∈ A, ∀ j ∈ A, D.lo i = D.lo j ∧ D.hi i = D.hi j

def Edge (D : Intervals T) (x : T → ℝ) (i : T) : Prop :=
  x i = D.lo i ∨ x i = D.hi i

def Boundary (D E : Intervals T) (A : Finset T) (x y : T → ℝ) : Prop :=
  ∀ i ∈ A, Edge D x i ∨ Edge E y i

def Corners (D E : Intervals T) (A : Finset T) (x y : T → ℝ) : Prop :=
  ∀ i ∈ A, Edge D x i ∧ Edge E y i

def Ordered (A : Finset T) (x y : T → ℝ) : Prop :=
  ∀ i ∈ A, ∀ j ∈ A, 0 ≤ (x i - x j) * (y i - y j)

def Strict (A : Finset T) (x y : T → ℝ) : Prop :=
  ∀ i ∈ A, ∀ j ∈ A, (x i, y i) ≠ (x j, y j) → 0 < (x i - x j) * (y i - y j)

def Two (A : Finset T) (x y : T → ℝ) : Prop :=
  ∀ i ∈ A, ∀ j ∈ A, ∀ l ∈ A,
    (x i,y i) = (x j,y j) ∨ (x i,y i) = (x l,y l) ∨ (x j,y j) = (x l,y l)

def One (A : Finset T) (x y : T → ℝ) : Prop :=
  ∀ i ∈ A, ∀ j ∈ A, (x i,y i) = (x j,y j)

variable [Fintype T] [DecidableEq T]

/-- In the paper the rows outside A are fixed, so this is the observed
column mean test with the number of retained rows cleared. -/
def MeanInside (D : Intervals T) (A : Finset T) : Prop :=
  ∀ x : T → ℝ, D.Allows x → ∀ i ∈ A,
    (Aᶜ.card : ℝ) * D.lo i ≤ ∑ j ∈ Aᶜ, x j ∧
    ∑ j ∈ Aᶜ, x j ≤ (Aᶜ.card : ℝ) * D.hi i

end PearsonSupport
