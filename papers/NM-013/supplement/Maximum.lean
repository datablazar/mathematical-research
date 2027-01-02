import Frequency

/-! A deterministic maximum estimate. The argument is on an actual circle,
with no probabilistic assumptions on the phases. The index starts at zero
for the frequencies, and at one for the products in the maximum. -/
open MeasureTheory Real Finset
noncomputable section
namespace Products

def G (k : ℕ → ℕ) (s : ℕ → ℝ) : ℕ → ℝ → ℝ
  | 0 => fun _ => 1
  | n+1 => fun x => G k s n x * (1 + wave (k n) (s n) x)

def Y (k : ℕ → ℕ) (s : ℕ → ℝ) : ℕ → ℝ → ℝ
  | 0 => fun _ => 0
  | n+1 => fun x => G k s (n+1) x + Y k s n x * major (wave (k n) (s n) x)

def peak (k : ℕ → ℕ) (s : ℕ → ℝ) : ℕ → ℝ → ℝ
  | 0 => fun _ => 0
  | n+1 => fun x => max (peak k s n x) (G k s (n+1) x)

variable {k : ℕ → ℕ} (s : ℕ → ℝ)

theorem moments (h0 : 0 < k 0) (h : ∀ n, 3*k n ≤ k (n+1)) (n : ℕ) :
    Band (k n) (G k s n) ∧ Band (k n) (Y k s n) ∧
    area (G k s n) = 2*π ∧ area (Y k s n) ≤ 24*(2*π) := by
  induction n with
  | zero =>
    refine ⟨Band.const h0 1,Band.const h0 0,?_,?_⟩
    · simp [G,area]
    simp only [Y,area]
    rw [intervalIntegral.integral_zero]
    positivity
  | succ n ih =>
    obtain ⟨bg,by',ig,iy⟩ := ih
    obtain ⟨g,hg⟩ := grow bg (h n) (s n)
    obtain ⟨y,hy⟩ := cover by' (h n) (s n)
    refine ⟨g,g.add y,hg.trans ig,?_⟩
    rw [Y,area_add]
    · rw [hy,show area (G k s (n+1)) = 2*π from hg.trans ig]
      linarith only [iy]
    · exact g.cont
    exact y.cont

variable (k)
theorem majorant (c : ℝ) (hl : -1 ≤ c) (hu : c ≤ 1) : √(1+c) ≤ major c := by
  rw [Real.sqrt_le_iff]
  unfold major
  have h : c^2 ≤ 1 := by nlinarith
  constructor
  · linarith
  nlinarith only [mul_nonneg (sq_nonneg c)
    (show 0 ≤ c^2-12*c+12 by nlinarith [sq_nonneg c])]

private theorem nonnegative (n : ℕ) (x : ℝ) : 0 ≤ G k s n x := by
  induction n with
  | zero => exact zero_le_one
  | succ n ih =>
    rw [G]
    exact mul_nonneg ih (by unfold wave; linarith [Real.neg_one_le_cos ((k n:ℝ)*x+s n)])

def total (F : ℕ → ℝ → ℝ) (n : ℕ) (x : ℝ) := ∑ i ∈ range n, F (i+1) x
def roots (k : ℕ → ℕ) (s : ℕ → ℝ) (n : ℕ) (x : ℝ) :=
  total (fun i x => √(G k s i x)) n x

private theorem plus (F : ℕ → ℝ → ℝ) (n : ℕ) (x : ℝ) :
    total F (n+1) x = total F n x + F (n+1) x := Finset.sum_range_succ _ _

private theorem cross (n : ℕ) (x : ℝ) :
    √(G k s n x)*roots k s n x ≤ Y k s n x ∧
    (roots k s n x)^2 ≤ 2*total (Y k s) n x - total (G k s) n x := by
  induction n with
  | zero => simp [roots,total,Y]
  | succ n ih =>
    let c := wave (k n) (s n) x
    have lo : -1 ≤ c := Real.neg_one_le_cos _
    have hi : c ≤ 1 := Real.cos_le_one _
    have le := majorant c lo hi
    have hn : 0 ≤ roots k s n x := by
      unfold roots total; exact sum_nonneg fun _ _ => sqrt_nonneg _
    have up : √(G k s (n+1) x) * roots k s n x ≤ Y k s n x * major c := by
      rw [G,sqrt_mul (nonnegative k s n x),mul_right_comm]
      exact mul_le_mul ih.1 le (sqrt_nonneg _) (mul_nonneg (sqrt_nonneg _) hn |>.trans ih.1)
    have v : roots k s (n+1) x = roots k s n x + √(G k s (n+1) x) := plus _ n x
    have eq := Real.sq_sqrt (nonnegative k s (n+1) x)
    rw [v,plus,plus,Y]
    unfold c at up
    constructor <;> linarith only [up,eq,ih.2]

private theorem dominates (n : ℕ) (x : ℝ) :
    0 ≤ peak k s n x ∧ ∀ j ∈ range n, G k s (j+1) x ≤ peak k s n x := by
  induction n with
  | zero => simp [peak]
  | succ n ih =>
    rw [peak]
    refine ⟨ih.1.trans (le_max_left _ _),?_⟩
    intro j hj
    by_cases eq : j=n
    · subst j; exact le_max_right _ _
    have lt := mem_range.mp hj
    exact (ih.2 j (mem_range.mpr (by omega))).trans (le_max_left _ _)

theorem product_formula (n : ℕ) (x : ℝ) :
    G k s n x = ∏ j ∈ range n, (1 + cos ((k j:ℝ)*x+s j)) := by
  induction n with
  | zero => simp [G]
  | succ n ih => simp only [G,ih,Finset.prod_range_succ,wave]

theorem peak_spec (n : ℕ) (x b : ℝ) :
    peak k s n x ≤ b ↔ 0 ≤ b ∧ ∀ i ∈ range n,
      (∏ j ∈ range (i+1), (1 + cos ((k j:ℝ)*x+s j))) ≤ b := by
  constructor
  · intro h
    obtain ⟨nn,le⟩ := dominates k s n x
    exact ⟨nn.trans h,fun i hi => (product_formula k s _ _).symm.le.trans ((le i hi).trans h)⟩
  rintro ⟨nn,le⟩
  induction n with
  | zero => exact nn
  | succ n ih =>
    simp only [peak,product_formula]
    exact max_le (ih (fun i hi => le i (mem_range.mpr (Nat.lt_succ_of_lt (mem_range.mp hi)))))
      (le n (mem_range.mpr (Nat.lt_succ_self n)))

theorem comparison (n : ℕ) (x : ℝ) :
    95*total (G k s) n x - 2*total (Y k s) n x ≤ 47^2*peak k s n x := by
  obtain ⟨hp,dom⟩ := dominates k s n x
  have u : total (G k s) n x ≤ √(peak k s n x)*roots k s n x := by
    unfold roots total
    rw [Finset.mul_sum]
    apply sum_le_sum
    intro i hi
    have m := mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt (dom i hi))
      (sqrt_nonneg (G k s (i+1) x))
    rwa [Real.mul_self_sqrt (nonnegative k s (i+1) x)] at m
  linarith only [u,(cross k s n x).2,Real.sq_sqrt hp,
    sq_nonneg (47*√(peak k s n x)-roots k s n x)]

private theorem total_area (F : ℕ → ℝ → ℝ) (hf : ∀ i, Continuous (F i)) (n : ℕ) :
    area (total F n) = ∑ i ∈ range n, area (F (i+1)) := by
  unfold area total
  exact intervalIntegral.integral_finsetSum fun i _ => (hf (i+1)).intervalIntegrable _ _

theorem maximum (h0 : 0 < k 0) (h : ∀ n, 3*k n ≤ k (n+1)) (n : ℕ) :
    ((n:ℝ)/47)*(2*π) ≤ ∫ x in (0:ℝ)..2*π, peak k s n x := by
  have mom := moments s h0 h
  have cg (i : ℕ) := (mom i).1.cont
  have cy (i : ℕ) := (mom i).2.1.cont
  have cp : Continuous (peak k s n) := by
    induction n with
    | zero => exact continuous_const
    | succ i ih => exact ih.max (cg _)
  have tg : Continuous (total (G k s) n) :=
    continuous_finsetSum _ (fun i _ => cg (i+1))
  have ty : Continuous (total (Y k s) n) :=
    continuous_finsetSum _ (fun i _ => cy (i+1))
  have ag : area (total (G k s) n) = n*(2*π) := by
    rw [total_area _ cg]
    simp_rw [fun i => (mom i).2.2.1]
    simp
  have ay : area (total (Y k s) n) ≤ n*(24*(2*π)) := by
    rw [total_area _ cy]
    simpa using (sum_le_sum (s := range n) (fun i _ => (mom (i+1)).2.2.2))
  have u := intervalIntegral.integral_mono_on (by positivity : (0:ℝ) ≤ 2*π)
    (Continuous.intervalIntegrable (μ := volume) (u := fun x => 95*total (G k s) n x - 2*total (Y k s) n x)
      (by fun_prop) _ _)
    (Continuous.intervalIntegrable (μ := volume) (u := fun x => 47^2*peak k s n x)
      (by fun_prop) _ _) (fun x _ => comparison k s n x)
  rw [intervalIntegral.integral_sub,intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul] at u
  · unfold area at ag ay
    linarith only [u,ag,ay]
  · exact Continuous.intervalIntegrable (by fun_prop) _ _
  exact Continuous.intervalIntegrable (by fun_prop) _ _

end Products
#print axioms Products.moments
#print axioms Products.comparison
#print axioms Products.maximum
