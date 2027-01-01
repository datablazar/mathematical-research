import Projection
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! Symmetric differences and passage to additive directions for an arbitrary
family of integrable waves. Every member survives a directional reduction. -/
open Filter Topology MeasureTheory
noncomputable section
namespace Reduction
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {Ω : Type*} [MeasurableSpace Ω]
variable (μ : Measure Ω) (W : Set (Ω → E))

def Pass (f : E → ℝ) : Prop :=
  ∀ u ∈ W, ∀ x : E, Integrable (fun ω => gap f x (u ω)) μ ∧
    0 ≤ ∫ ω, gap f x (u ω) ∂μ

variable {μ W} {f : E → ℝ} {K : ℝ} {e : E} {P : Submodule ℝ E}
theorem gap_flat (hf : Regular f K) (hp : Flat f P) (x v p : E) (h : p ∈ P) :
    gap f x v = gap f x (v-p) := by
  have neg := hp p h (-p)
  rw [neg_add_cancel,at_zero hf] at neg
  unfold gap
  rw [show x+(v-p)=x+v+(-p) by module, show x-(v-p)=x-v+p by module,
      hp (-p) (P.neg_mem h),hp p h]
  linarith only [neg]

theorem gap_lip (hf : Regular f K) (x v w : E) :
    |gap f x v - gap f x w| ≤ 2*K*‖v-w‖ := by
  have a := hf.lip (x+v) (x+w)
  have b := hf.lip (x-v) (x-w)
  rw [show x+v-(x+w)=v-w by module] at a
  rw [show x-v-(x-w)=w-v by module,norm_sub_rev] at b
  unfold gap
  rw [abs_le]
  constructor <;> linarith only [(abs_le.mp a).1,(abs_le.mp a).2,(abs_le.mp b).1,(abs_le.mp b).2]

private theorem gap_norm (hf : Regular f K) (x v : E) :
    ‖gap f x v‖ ≤ 2*K*‖v‖ := by
  have a := gap_lip hf x v 0
  rw [show gap f x 0=0 by simp [gap]; ring,sub_zero,sub_zero] at a
  exact a

theorem pass_reduce (hi : ∀ u ∈ W, Integrable u μ) (hf : Regular f K)
    (hw : Pass μ W f) (he : Line f e) : Pass μ W (reduce f e) := by
  intro u hu x
  let F (n : ℕ) (ω : Ω) := gap f (x+(n:ℝ) • e) (u ω)
  let G (ω : Ω) := gap (reduce f e) x (u ω)
  have lim : ∀ᵐ ω ∂μ, Tendsto (fun n => F n ω) atTop (𝓝 (G ω)) := by
    filter_upwards with ω
    have a (y : E) := (approach hf he y).comp (tendsto_natCast_atTop_atTop (R:=ℝ))
    apply (((a (x+u ω)).add (a (x-u ω))).sub ((a x).const_mul 2)).congr'
    filter_upwards with n
    simp only [Function.comp_apply,slide,F,gap]
    rw [show x+u ω+(n:ℝ) • e = x+(n:ℝ) • e+u ω by module,
      show x-u ω+(n:ℝ) • e = x+(n:ℝ) • e-u ω by module]
    ring
  have meas (n : ℕ) : AEStronglyMeasurable (F n) μ :=
    (hw u hu (x+(n:ℝ) • e)).1.aestronglyMeasurable
  have bound := (hi u hu).norm.const_mul (2*K)
  have bd (n : ℕ) : ∀ᵐ ω ∂μ, ‖F n ω‖ ≤ 2*K*‖u ω‖ :=
    Eventually.of_forall fun ω => gap_norm hf _ _
  constructor
  · exact bound.mono' (aestronglyMeasurable_of_tendsto_ae atTop meas lim)
      (Eventually.of_forall fun ω => gap_norm (regular_reduce hf he) _ _)
  apply ge_of_tendsto (tendsto_integral_of_dominated_convergence _ meas bound bd lim)
  exact Eventually.of_forall fun n => (hw u hu (x+(n:ℝ) • e)).2


theorem flat_linear {g : E → ℝ} (hg : Regular g K) (flat : Flat g ⊤) :
    ∃ ℓ : E →ₗ[ℝ] ℝ, ∀ x, ℓ x = g x := by
  have plus (x y : E) := flat y (Submodule.mem_top) x
  have neg (y : E) : g (-y) = -g y := by
    have a := plus y (-y)
    rw [add_neg_cancel,at_zero hg] at a
    linarith only [a]
  have hom (s : ℝ) (x : E) : g (s • x) = s*g x := by
    rcases le_total 0 s with h|h
    · exact hg.hom s h x
    have a := hg.hom (-s) (neg_nonneg.mpr h) x
    rw [neg_smul,neg,neg_mul] at a
    exact neg_inj.mp a
  exact ⟨{toFun := g, map_add' := plus, map_smul' := fun s x => hom s x},fun _ => rfl⟩


end Reduction
#print axioms Reduction.pass_reduce
