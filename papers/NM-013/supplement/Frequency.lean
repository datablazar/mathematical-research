import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.Linarith

/-! Exact frequency separation on one full circle, with arbitrary phases. -/
open MeasureTheory Real
noncomputable section
namespace Products

def wave (k : ℕ) (s x : ℝ) := Real.cos (k*x+s)
def major (c : ℝ) := 1+c/2-c^2/12
def area (f : ℝ → ℝ) := ∫ x in (0:ℝ)..2*π, f x

structure Band (d : ℕ) (f : ℝ → ℝ) : Prop where
  cont : Continuous f
  high : ∀ m : ℕ, d ≤ m → ∀ s : ℝ, area (fun x => f x * wave m s x) = 0

theorem area_add {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g) :
    area (fun x => f x+g x) = area f+area g :=
  intervalIntegral.integral_add (hf.intervalIntegrable _ _) (hg.intervalIntegrable _ _)

theorem area_lin {f g h : ℝ → ℝ} (a b c : ℝ) (hf : Continuous f) (hg : Continuous g)
    (hh : Continuous h) :
    area (fun x => a*f x + b*g x + c*h x) = a*area f + b*area g + c*area h := by
  rw [area_add,area_add]
  · simp only [area,intervalIntegral.integral_const_mul]
  all_goals fun_prop

theorem wave_cont (m : ℕ) (s : ℝ) : Continuous (wave m s) := by unfold wave; fun_prop

theorem Band.const {d : ℕ} (hd : 0 < d) (c : ℝ) : Band d (fun _ => c) := by
  refine ⟨continuous_const,?_⟩
  intro m hm s
  have ne : (m:ℝ) ≠ 0 := by exact_mod_cast (hd.trans_le hm).ne'
  unfold wave area
  rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_comp_mul_add cos ne,integral_cos,
    add_comm _ s,Real.sin_add_nat_mul_two_pi,mul_zero,zero_add]
  simp

variable {d d' k : ℕ} {f g h : ℝ → ℝ}

theorem Band.add (hf : Band d f) (hg : Band d g) : Band d (fun x => f x+g x) := by
  refine ⟨hf.cont.add hg.cont,?_⟩
  intro m hm s
  simp only [add_mul]
  rw [area_add, hf.high m hm,hg.high m hm,zero_add]
  · exact hf.cont.mul (wave_cont m s)
  exact hg.cont.mul (wave_cont m s)

private theorem shifted (hf : Band d f) (s t : ℝ) {m : ℕ} (hm : d+k ≤ m) :
    area (fun x => f x*wave k s x*wave m t x) = 0 := by
  have h : (fun x => f x*wave k s x*wave m t x) =
      fun x => (f x * wave (m-k) (t-s) x + f x * wave (m+k) (t+s) x)/2 := by
    funext x
    unfold wave
    rw [Nat.cast_add,Nat.cast_sub (by omega),
      show ((m:ℝ)-k)*x+(t-s)=m*x+t-(k*x+s) by ring,
      show ((m:ℝ)+k)*x+(t+s)=m*x+t+(k*x+s) by ring, ← mul_add,← Real.two_mul_cos_mul_cos]
    ring
  rw [h,show area (fun x => (f x*wave (m-k) (t-s) x + f x*wave (m+k) (t+s) x)/2)
    = area (fun x => f x*wave (m-k) (t-s) x + f x*wave (m+k) (t+s) x)/2
      from intervalIntegral.integral_div _ _,
      area_add, hf.high (m-k) (by omega),hf.high (m+k) (by omega)]
  · norm_num
  · exact hf.cont.mul (wave_cont _ _)
  exact hf.cont.mul (wave_cont _ _)

private theorem combine (hf : Band k f) (hd : 3*k ≤ d') (s a b c : ℝ) :
    let v := fun x => a*f x+b*(f x*wave k s x)+c*(f x*wave (2*k) (2*s) x)
    Band d' v ∧ area v = a*area f := by
  let g := fun x => f x*wave k s x
  let h := fun x => f x*wave (2*k) (2*s) x
  have hg : Continuous g := hf.cont.mul (wave_cont _ _)
  have hh : Continuous h := hf.cont.mul (wave_cont _ _)
  refine ⟨⟨((continuous_const.mul hf.cont).add (continuous_const.mul hg)).add (continuous_const.mul hh),?_⟩,?_⟩
  · intro m hm t
    have rel : (fun x => (a*f x+b*g x+c*h x)*wave m t x) =
        fun x => a*(f x*wave m t x)+b*(g x*wave m t x)+c*(h x*wave m t x) := by
      funext x; ring
    have wc := wave_cont m t
    change area (fun x => (a*f x+b*g x+c*h x)*wave m t x) = 0
    rw [rel,area_lin, hf.high m (by omega)]
    case hf => exact hf.cont.mul wc
    case hg => exact hg.mul wc
    case hh => exact hh.mul wc
    unfold g h
    rw [shifted hf s t (by omega),shifted hf (2*s) t (by omega)]
    ring
  rw [area_lin a b c hf.cont hg hh]
  unfold g h
  rw [hf.high k le_rfl,hf.high (2*k) (by omega)]
  ring

theorem grow (hf : Band k f) (hd : 3*k ≤ d') (s : ℝ) :
    Band d' (fun x => f x*(1+wave k s x)) ∧
    area (fun x => f x*(1+wave k s x)) = area f := by
  have h := combine hf hd s 1 1 0
  simp only [one_mul,zero_mul,add_zero] at h
  simpa only [mul_add,mul_one] using h

theorem cover (hf : Band k f) (hd : 3*k ≤ d') (s : ℝ) :
    Band d' (fun x => f x*major (wave k s x)) ∧
    area (fun x => f x*major (wave k s x)) = (23/24)*area f := by
  have eq : (fun x => f x*major (wave k s x)) = fun x =>
      23/24*f x+1/2*(f x*wave k s x)+(-1/24)*(f x*wave (2*k) (2*s) x) := by
    funext x
    unfold major wave
    push_cast
    rw [show 2*(k:ℝ)*x+2*s=2*(k*x+s) by ring,Real.cos_two_mul]
    ring
  rw [eq]
  exact combine hf hd s _ _ _

end Products
#print axioms Products.grow
#print axioms Products.cover
