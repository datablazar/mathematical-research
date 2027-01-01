module
public import BlueSkies.CoverageNextAlternator

/-! Centre the savings energy at the even degree 2p. The direction in
which the row count changes is encoded by k = p ± 1. -/
@[expose] public section
noncomputable section
namespace BlueSkies.CoverageScales.Triples.OddCycle
open Finset Duality Laws
open scoped Classical

variable {d p k s : ℕ} {J : Type} [Fintype J]


structure Band (d p k s : ℕ) : Prop where
  large : 4 ≤ d
  odd : ¬ Even d
  positive : 0 < p
  active : 0 < k
  near : k=p+1 ∨ p=k+1
  part : 0 < s
  small : 2*s < d

def rows (d p k s : ℕ) := (d-s)*p + s*k

def b (p : ℕ) := 1/(2*(p:ℝ)+1)

def diff (p k : ℕ) := (k:ℝ)-p

def centre (d p k s : ℕ) :=
  d*(p:ℝ)*b p + diff p k * s * b p / (p+k+1)

def scale (p k s : ℕ) := s * b p ^ 2 / (p+k+1)

theorem b_pos (p : ℕ) : 0 < b p := by unfold b;positivity

theorem b_eq (p : ℕ) : (2*(p:ℝ)+1)*b p = 1 := by unfold b;field_simp

theorem diff_sq (pk : k=p+1 ∨ p=k+1) : diff p k ^2 = 1 := by
  rcases pk with h|h <;> simp [diff,h]

theorem rows_eq (h : Band d p k s) :
    (rows d p k s:ℝ) = d*(p:ℝ)+diff p k*s := by
  rw [rows,Nat.cast_add,Nat.cast_mul,Nat.cast_mul,Nat.cast_sub (by have := h.small;omega)]
  unfold diff
  ring

theorem centre_eq (h : Band d p k s) :
    centre d p k s + scale p k s = d*(p:ℝ)*b p + diff p k*s*b p^2 := by
  have e := diff_sq h.near
  unfold centre scale b
  field_simp
  unfold diff at *
  linarith only [congrArg (fun x : ℝ => x*s) e]

theorem centre_F (h : Band d p k s) :
    centre d p k s = F d (if p < k then p+k-1 else p+k) (if p < k then 2*s else d-2*s) := by
  have hs : 2*s ≤ d := h.small.le
  rcases h.near with hk|hp
  · subst k
    simp only [Nat.lt_succ_self,↓reduceIte,show p+(p+1)-1=2*p by omega,centre,F,diff,b,f]
    push_cast
    field_simp
    ring
  subst p
  simp only [Nat.not_succ_lt_self,↓reduceIte,show k+1+k=2*k+1 by omega,centre,F,diff,b,f,
    Nat.cast_sub hs]
  push_cast
  field_simp
  ring

variable [NeZero d]

def bundle (c a : J → Fin d) (j : J) := if c j+1=a j then c j else a j

theorem by_bundle (c a : J → Fin d) (adj : ∀ j, c j+1=a j ∨ a j+1=c j)
    (v : J → ℝ) (i : Fin d) :
    D c a v i = wt (bundle c a) v i + wt (bundle c a) v (i-1) := by
  simp only [D,wt,←sum_add_distrib]
  apply sum_congr rfl
  intro j _
  by_cases h : c j+1=a j
  · simp only [sel,bundle,↓reduceIte,eq_sub_iff_add_eq,h]
  rw [add_comm]
  simp only [sel,bundle,ite_eq_right h,eq_sub_iff_add_eq,(adj j).resolve_left h]

theorem centered_energy [LinearOrder J] (c a : J → Fin d)
    (adj : ∀ j, c j+1=a j ∨ a j+1=c j) {v : J → ℝ} (sol : Solves (entry c a) v) (p : ℕ) :
    let x := fun i => wt (bundle c a) v i - p*b p
    (∑ i, (x i+x (i-1))^2)/2 + (∑ j, (v j-b p)^2) =
    d*(p:ℝ)*b p + ((Fintype.card J:ℝ)-d*p)*b p^2 - ∑ j, v j := by
  intro x
  have he (i : Fin d) : x i + x (i-1) = D c a v i - 2*p*b p := by
    rw [by_bundle c a adj]
    unfold x
    ring
  simp only [he,sub_sq,sum_sub_distrib,sum_add_distrib,sum_const,card_univ,
    Fintype.card_fin,nsmul_eq_mul,←sum_mul,←mul_sum,sum_D]
  have e := solved_energy c a sol
  unfold ss at e
  have k := b_eq p
  linarith only [e,congrArg (fun y : ℝ => y * ∑ j, v j) k,
    congrArg (fun y : ℝ => y*d*p*b p) k]

end BlueSkies.CoverageScales.Triples.OddCycle
