import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.Topology.Order.MonotoneConvergence
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.FieldSimp

/-! Direction removal without differentiating. We retain the entire ambient space.
A resolved subspace acts by additive translations, so it drops out of any
symmetric second difference. -/
open Filter Topology
noncomputable section
namespace Reduction
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def gap (f : E → ℝ) (x v : E) : ℝ := f (x+v) + f (x-v) - 2*f x
def Flat (f : E → ℝ) (P : Submodule ℝ E) :=
  ∀ v ∈ P, ∀ x, f (x+v) = f x + f v
def Line (f : E → ℝ) (e : E) :=
  ∀ x : E, ∀ t : ℝ, 0 ≤ gap f x (t • e)
structure Regular (f : E → ℝ) (K : ℝ) : Prop where
  lip : ∀ x y, |f x - f y| ≤ K * ‖x-y‖
  hom : ∀ (s : ℝ), 0 ≤ s → ∀ x : E, f (s • x) = s*f x

theorem at_zero {f : E → ℝ} {K : ℝ} (hf : Regular f K) : f 0 = 0 := by
  simpa using hf.hom 0 le_rfl 0

-- A midpoint-convex function bounded above on the right is nonincreasing.
private theorem decreasing {g : ℝ → ℝ} (mid : ∀ x a, 2*g x ≤ g (x+a)+g (x-a))
    {M : ℝ} (bd : ∀ t, 0 ≤ t → g t ≤ M) : Antitone g := by
  intro x y xy
  by_contra! h
  have d : 0 < y-x := sub_pos.mpr (lt_of_le_of_ne xy (by intro e; subst y; exact lt_irrefl _ h))
  have step (n : ℕ) : g (x+n*(y-x)) ≥ g x + n*(g y-g x) ∧
      g (x+(n+1:ℝ)*(y-x)) ≥ g (x+n*(y-x)) + (g y-g x) := by
    induction n with
    | zero => simp
    | succ n ih =>
      push_cast
      have z := mid (x+(n+1:ℝ)*(y-x)) (y-x)
      rw [show x+(n+1:ℝ)*(y-x)-(y-x) = x+n*(y-x) by ring,
          show x+(n+1:ℝ)*(y-x)+(y-x) = x+(n+1+1:ℝ)*(y-x) by ring] at z
      constructor <;> linarith only [ih.1,ih.2,z]
  obtain ⟨n,hn⟩ := exists_nat_gt (max ((-x)/(y-x)) ((M-g x)/(g y-g x)))
  have a := (div_lt_iff₀ d).mp ((le_max_left _ _).trans_lt hn)
  have b := (div_lt_iff₀ (sub_pos.mpr h)).mp ((le_max_right _ _).trans_lt hn)
  have c := bd (x+n*(y-x)) (by linarith)
  linarith only [b,c,(step n).1]

def slide (f : E → ℝ) (e : E) (t : ℝ) (x : E) := f (x+t • e)-t*f e
def reduce (f : E → ℝ) (e : E) (x : E) := ⨅ t : ℝ, slide f e t x

variable {f : E → ℝ} {K : ℝ} {e : E} {P : Submodule ℝ E}
private theorem monotone_slide (hf : Regular f K) (he : Line f e) (x : E) :
    Antitone (fun t => slide f e t x) := by
  apply decreasing (M := K*‖x‖)
  · intro t s
    have h := he (x+t • e) s
    unfold gap at h
    rw [show x+t • e+s • e=x+(t+s) • e by module,
      show x+t • e-s • e=x+(t-s) • e by module] at h
    unfold slide
    linarith only [h]
  intro t ht
  have h := hf.lip (x+t • e) (t • e)
  rw [add_sub_cancel_right,hf.hom t ht] at h
  exact (abs_le.mp h).2

private theorem below (hf : Regular f K) (he : Line f e) (x : E) :
    BddBelow (Set.range (fun t => slide f e t x)) := by
  refine ⟨-(K*‖x‖),?_⟩
  rintro _ ⟨t,rfl⟩
  let s := max 0 t
  have h := hf.lip (x+s • e) (s • e)
  rw [add_sub_cancel_right,hf.hom s (le_max_left _ _)] at h
  exact (abs_le.mp h).1.trans (monotone_slide hf he x (le_max_right 0 t))

theorem approach (hf : Regular f K) (he : Line f e) (x : E) :
    Tendsto (fun t => slide f e t x) atTop (𝓝 (reduce f e x)) :=
  tendsto_atTop_ciInf (monotone_slide hf he x) (below hf he x)

theorem minorant (hf : Regular f K) (he : Line f e) (x : E) :
    reduce f e x ≤ f x := by
  have h := ciInf_le (below hf he x) (0:ℝ)
  simpa [slide, reduce] using h

theorem regular_reduce (hf : Regular f K) (he : Line f e) :
    Regular (reduce f e) K := by
  constructor
  · intro x y
    apply le_of_tendsto (((approach hf he x).sub (approach hf he y)).abs)
    filter_upwards with t
    unfold slide
    simpa only [sub_sub_sub_cancel_right,add_sub_add_right_eq_sub] using
      hf.lip (x+t • e) (y+t • e)
  intro s hs x
  rcases hs.eq_or_lt with hs0|hs0
  · subst s
    rw [zero_smul,zero_mul]
    apply tendsto_nhds_unique (approach hf he 0)
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop (0:ℝ)] with t ht
    simp [slide,hf.hom t ht]
  have a := (approach hf he (s • x)).comp (tendsto_id.const_mul_atTop hs0)
  apply tendsto_nhds_unique a
  apply ((approach hf he x).const_mul s).congr'
  filter_upwards with t
  change s*slide f e t x = slide f e (s*t) (s • x)
  unfold slide
  rw [mul_smul,← smul_add,hf.hom s hs]; ring

theorem flat_reduce (hf : Regular f K) (he : Line f e) (hp : Flat f P) :
    Flat (reduce f e) (P ⊔ Submodule.span ℝ {e}) := by
  have a (x v : E) (h : v ∈ P) (r : ℝ) :
      reduce f e (x+(v+r • e)) = reduce f e x + (f v + r*f e) := by
    apply tendsto_nhds_unique (approach hf he _)
    have shifted := (approach hf he x).comp (tendsto_atTop_add_const_right atTop r tendsto_id)
    apply (shifted.add_const (f v + r*f e)).congr'
    filter_upwards with t
    change slide f e (t+r) x + (f v + r*f e) = slide f e t (x+(v+r • e))
    unfold slide
    rw [show x+(v+r • e)+t • e = x+(t+r) • e + v by module, hp v h]
    ring
  intro y hy x
  obtain ⟨v,hv,z,hz,rfl⟩ := Submodule.mem_sup.mp hy
  obtain ⟨r,rfl⟩ := Submodule.mem_span_singleton.mp hz
  have h0 := a 0 v hv r
  rw [zero_add,at_zero (regular_reduce hf he),zero_add] at h0
  rw [a x v hv r,h0]

end Reduction
#print axioms Reduction.flat_reduce
