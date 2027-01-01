module
public import BlueSkies.CoverageNextCyclePrice

/-! The adjacent totals differ from the even-degree centre by order
p⁻². Oddness then gives the same precision for single totals. -/
@[expose] public section
noncomputable section
namespace BlueSkies.CoverageScales.Triples.OddCycle
open Finset Duality Laws
open scoped Classical

variable {d p k s : ℕ} [NeZero d] {J : Type} [Fintype J]


namespace Orbit
variable (S : Orbit d p k s)

def x (i : Fin d) := S.T i - p*b p

def y (i : Fin d) := S.x i + S.x (i-1)

def delta (i : Fin d) := (size p k s i:ℝ)-p

theorem shifted (i : Fin d) : (size p k s i:ℝ)*S.y i = delta (p:=p) (k:=k)
    (s:=s) i*b p-S.x i := by
  unfold y x delta
  linarith only [S.equation i,congrArg (fun r : ℝ => size p k s i * r) (b_eq p)]

theorem rough (i : Fin d) : |S.x i| ≤ b p := by
  have hmin := min_bound S.band
  have near := S.band.near
  have m : (p:ℝ) ≤ min (p:ℝ) k+1 := by norm_cast;omega
  have h : 1 ≤ (p:ℝ) := by exact_mod_cast S.band.positive
  have e : (1:ℝ)/2 - min (p:ℝ) k / (2*(min (p:ℝ) k + 1)) ≤ 3*b p/2 := by
    unfold b
    field_simp
    linarith
  unfold x
  rw [abs_le]
  constructor
  · linarith only [e,S.lower i,b_eq p]
  linarith only [S.upper i,b_eq p,b_pos p]

omit [NeZero d] in
theorem delta_abs (h : Band d p k s) (i : Fin d) :
    |delta (p:=p) (k:=k) (s:=s) i| ≤ 1 := by
  have e := h.near
  rw [abs_le,delta]
  rcases e with e|e <;> rw [size] <;> split <;> simp [e]

theorem pair_bound (i : Fin d) : |S.y i| ≤ 2*b p / min (p:ℝ) k := by
  have he := abs_sub (delta (p:=p) (k:=k) (s:=s) i*b p) (S.x i)
  rw [←S.shifted i,abs_mul,abs_of_nonneg (Nat.cast_nonneg _),abs_mul,
    abs_of_pos (b_pos p)] at he
  apply (le_div_iff₀' (zero_lt_one.trans_le (min_bound S.band))).mpr
  apply (mul_le_mul_of_nonneg_right (size_range S.band i).1 (abs_nonneg _)).trans
  have h := mul_le_of_le_one_left (b_pos p).le (delta_abs S.band i)
  exact he.trans (by linarith only [h,S.rough i])

theorem sharp (g : Fin d) : |S.x g| ≤ d*b p / min (p:ℝ) k := by
  have he : |2*S.x g| ≤ ∑ _i : Fin d, 2*b p / min (p:ℝ) k := by
    rw [←alternate S.band.large S.band.odd S.x g]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => ?_)
    have t : |shade g i|=1 := by unfold shade; split <;> norm_num
    rw [abs_mul,t,one_mul]
    exact S.pair_bound i
  rw [abs_mul,abs_of_pos zero_lt_two,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at he
  simp only [div_eq_mul_inv] at he ⊢
  linarith only [he]

theorem local_bound (i : Fin d) :
    delta (p:=p) (k:=k) (s:=s) i*S.y i ≤
      (if i.val<s then (1:ℝ) else 0)*(b p*(1+d/min (p:ℝ) k)/k) := by
  by_cases h : i.val<s
  case neg => simp [delta,size,h]
  have hk : 0 < (k:ℝ) := by exact_mod_cast S.band.active
  have eq := S.shifted i
  simp only [delta,size,h,↓reduceIte,one_mul] at eq ⊢
  apply (le_div_iff₀ hk).mpr
  have e : |(k:ℝ)-p| = 1 := by
    rcases S.band.near with t|t <;> simp [t]
  have le : -((k:ℝ)-p)*S.x i ≤ d*b p / min (p:ℝ) k := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul,abs_neg,e,one_mul]
    exact S.sharp i
  have sq := diff_sq S.band.near
  unfold diff at sq
  simp only [div_eq_mul_inv] at le ⊢
  linarith only [congrArg (fun r : ℝ => r*((k:ℝ)-p)) eq,
    congrArg (fun r : ℝ => r*b p) sq,le]

end Orbit

end BlueSkies.CoverageScales.Triples.OddCycle
