import Means
import Periodic
import Envelope
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.MeasureTheory.Measure.Regular

/-! Cutoff waves in Section 2.1. One coordinate is a uniform real interval.
The other coordinates may have any probability law. The phase shift may
depend on all those coordinates and on the frequency index. For the open
cube we prove this decomposition, select smooth cutoffs and derive the
wave law from a uniform power estimate on the jet residual. Computing the
derivatives of the differential operators remains a hypothesis. -/
open MeasureTheory Real Filter Topology Set
noncomputable section
namespace Reduction

/-- Lebesgue measure on the unit interval, ignoring endpoints of measure zero. -/
def unitAxis : Measure ℝ := volume.restrict (Ioc 0 1)

instance unitAxis_probability : IsProbabilityMeasure unitAxis :=
  ⟨by simp [unitAxis]⟩

private theorem bounded_period {E : Type*} [NormedAddCommGroup E] {W : ℝ → E}
    (hc : Continuous W) (hp : Function.Periodic W (2*π)) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ t, ‖W t‖ ≤ B := by
  have r : IsCompact (range W) := by
    rw [← hp.image_Icc (by positivity) 0]
    exact isCompact_Icc.image hc
  obtain ⟨B,h⟩ := r.exists_bound_of_continuousOn continuousOn_id
  exact ⟨B, (norm_nonneg (W 0)).trans (h _ (mem_range_self 0)), fun t => h _ (mem_range_self t)⟩

variable {Ω Y : Type*} [MeasurableSpace Ω] [MeasurableSpace Y]
variable (ν : Measure Y) [IsProbabilityMeasure ν]

/-- Fubini in the oscillating coordinate preserves the one-dimensional error
bound, independently of the measurable shift on the remaining coordinates. -/
theorem product_periodic_error {F : ℝ → ℝ} {M L : ℝ}
    (cont : Continuous F) (per : Function.Periodic F (2*π)) (bd : ∀ x, |F x| ≤ M)
    (hL : L ≠ 0) {d : Y → ℝ} (hd : Measurable d) :
    |(∫ p, F (L*p.1 + d p.2) ∂unitAxis.prod ν) -
        (2*π)⁻¹ * ∫ θ in (0:ℝ)..2*π, F θ| ≤ π*M/|L| := by
  let g := fun p : ℝ × Y => F (L*p.1 + d p.2)
  let c := (2*π)⁻¹ * ∫ θ in (0:ℝ)..2*π, F θ
  have mg : Measurable g := cont.measurable.comp
    ((measurable_const.mul measurable_fst).add (hd.comp measurable_snd))
  have ig : Integrable g (unitAxis.prod ν) :=
    Integrable.of_bound mg.aestronglyMeasurable M
      (Eventually.of_forall fun _ => by rw [Real.norm_eq_abs]; exact bd _)
  have est (y : Y) : ‖(∫ x, g (x,y) ∂unitAxis) - c‖ ≤ π*M/|L| := by
    have e := periodic_error cont per bd 0 1 (d y) hL
    rw [intervalIntegral.integral_of_le zero_le_one, sub_zero, one_div] at e
    rw [Real.norm_eq_abs]
    exact e
  have b := norm_integral_le_of_norm_le_const (μ := ν) (Eventually.of_forall est)
  rw [integral_sub ig.integral_prod_right (integrable_const c), integral_const,
      probReal_univ, one_smul, mul_one, Real.norm_eq_abs] at b
  rw [← integral_prod_symm g ig] at b
  exact b

variable {ν} {μ : Measure Ω}

/-- Pulling back along a probability-preserving parametrisation exhibits
one coordinate with diverging absolute frequency. No independence between
the shifts at different indices is required. -/
def ProductPhase (μ : Measure Ω) (ν : Measure Y) (θ : ℕ → Ω → ℝ) : Prop :=
  (∀ n, Measurable (θ n)) ∧
  ∃ p : ℝ × Y → Ω, MeasurePreserving p (unitAxis.prod ν) μ ∧
  ∃ L : ℕ → ℝ, Tendsto (fun n => |L n|) atTop atTop ∧
  ∃ d : ℕ → Y → ℝ, (∀ n, Measurable (d n)) ∧
    ∀ n, ∀ᵐ z ∂unitAxis.prod ν, θ n (p z) = L n*z.1 + d n z.2

/-- The integral of a continuous periodic function of these phases
converges to its period average. -/
theorem ProductPhase.average {θ : ℕ → Ω → ℝ} (phase : ProductPhase μ ν θ)
    {F : ℝ → ℝ} (hc : Continuous F) (hp : Function.Periodic F (2*π)) :
    Tendsto (fun n => ∫ x, F (θ n x) ∂μ) atTop
      (𝓝 ((2*π)⁻¹ * ∫ t in (0:ℝ)..2*π, F t)) := by
  obtain ⟨M,_,bound⟩ := bounded_period hc hp
  simp only [Real.norm_eq_abs] at bound
  obtain ⟨hθ,p,mp,L,freq,d,hd,form⟩ := phase
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (tendsto_const_nhds.div_atTop freq (a := π*M)) (Eventually.of_forall fun _ => norm_nonneg _)
  filter_upwards [freq.eventually (eventually_gt_atTop 0)] with n hn
  have eq : (∫ x, F (θ n x) ∂μ) = ∫ z, F (L n*z.1 + d n z.2) ∂unitAxis.prod ν := by
    rw [← mp.map_eq, integral_map (f := fun x => F (θ n x)) mp.measurable.aemeasurable
      (hc.measurable.comp (hθ n)).aestronglyMeasurable]
    apply integral_congr_ae
    filter_upwards [form n] with z hz
    exact congrArg F hz
  rw [Real.norm_eq_abs,eq]
  exact product_periodic_error ν hc hp bound (abs_pos.mp hn) (hd n)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [IsProbabilityMeasure μ]

/-- An actual test is within τ of χ times a bounded model wave.
A K-Lipschitz observation thus costs at most K(τ+B μ(S)), even when
the cutoff and its derivative bounds depend on the exceptional set. -/
theorem cutoff_error {u w : Ω → E} {χ : Ω → ℝ} {S : Set Ω} {F : E → ℝ} {K τ B : ℝ}
    (hk : 0 ≤ K) (lip : LipBound F K) (hu : Integrable u μ) (hw : Integrable w μ)
    (bd : ∀ x, ‖w x‖ ≤ B) (hs : MeasurableSet S)
    (good : ∀ᵐ x ∂μ, 0 ≤ χ x ∧ χ x ≤ 1 ∧ (x ∉ S → χ x = 1) ∧
      ‖u x - χ x • w x‖ ≤ τ) :
    |(∫ x, F (u x) ∂μ) - ∫ x, F (w x) ∂μ| ≤ K * (τ + μ.real S * B) := by
  have iu : Integrable (fun x => F (u x)) μ := by
    simpa only [zero_add] using lip.integrable_shift hk hu 0
  have iw : Integrable (fun x => F (w x)) μ := by
    simpa only [zero_add] using lip.integrable_shift hk hw 0
  have e : ∀ᵐ x ∂μ, ‖F (u x) - F (w x)‖ ≤ K * (τ + S.indicator (fun _ => B) x) := by
    filter_upwards [good] with x h
    rw [Real.norm_eq_abs]
    refine (lip _ _).trans (mul_le_mul_of_nonneg_left ?_ hk)
    refine (norm_sub_le_norm_sub_add_norm_sub (u x) (χ x • w x) (w x)).trans (add_le_add h.2.2.2 ?_)
    by_cases hmem : x ∈ S
    · rw [indicator_of_mem hmem, show χ x • w x - w x = (χ x - 1) • w x by rw [sub_smul, one_smul], norm_smul,
          Real.norm_eq_abs, abs_of_nonpos (sub_nonpos.mpr h.2.1)]
      exact (mul_le_of_le_one_left (norm_nonneg _) (by linarith only [h.1])).trans (bd x)
    rw [h.2.2.1 hmem, one_smul, sub_self, norm_zero, indicator_of_notMem hmem]
  have ind := (integrable_const (μ := μ) B).indicator hs
  have b := norm_integral_le_of_norm_le (((integrable_const τ).add ind).const_mul K) e
  simp only [Pi.add_apply] at b
  rw [integral_sub iu iw, Real.norm_eq_abs, integral_const_mul, integral_add (integrable_const τ) ind,
      integral_const, integral_indicator_const B hs, probReal_univ, one_smul, smul_eq_mul] at b
  exact b

/-- For each boundary volume budget fix a cutoff χ, equal to one outside
a set S of at most that volume. Eventually the jet error against χ times
the model wave is at most any prescribed τ. There is no observable,
integral approximation, or interchange of the two limits in this input. -/
def CutoffJets (μ : Measure Ω) (T : Set (Ω → E)) (w : ℕ → Ω → E) : Prop :=
  ∀ ρ : ℝ, 0 < ρ → ∃ S : Set Ω, ∃ χ : Ω → ℝ, MeasurableSet S ∧ μ.real S ≤ ρ ∧
    ∀ τ : ℝ, 0 < τ → ∀ᶠ n in atTop, ∃ g : T, Integrable g.val μ ∧
      ∀ᵐ x ∂μ, 0 ≤ χ x ∧ χ x ≤ 1 ∧ (x ∉ S → χ x = 1) ∧
        ‖g.val x - χ x • w n x‖ ≤ τ

theorem cutoff_observable {θ : ℕ → Ω → ℝ} {W : ℝ → E} {T : Set (Ω → E)}
    (phase : ProductPhase μ ν θ) (cont : Continuous W) (per : Function.Periodic W (2*π))
    (jets : CutoffJets μ T (fun n x => W (θ n x)))
    {K ε : ℝ} (hk : 0 ≤ K) {F : E → ℝ} (lip : LipBound F K) (he : 0 < ε) :
    ∃ g : T, |(∫ x, F (g.val x) ∂μ) -
      (2*π)⁻¹ * ∫ t in (0:ℝ)..2*π, F (W t)| ≤ ε := by
  have cF : Continuous F := by
    apply LipschitzWith.continuous (K := ⟨K,hk⟩)
    apply LipschitzWith.of_dist_le_mul
    intro x y
    rw [Real.dist_eq,dist_eq_norm]
    exact lip _ _
  have avg := phase.average (F := fun t => F (W t)) (cF.comp cont) (fun t => congrArg F (per t))
  obtain ⟨B,hb,bd⟩ := bounded_period cont per
  let τ := ε/(2*(K*(1+B)+1))
  have ht : 0 < τ := by unfold τ; positivity
  have small : K*(τ+τ*B) ≤ ε/2 := by
    unfold τ
    field_simp
    linarith only [he]
  obtain ⟨S,χ,ms,hs,near⟩ := jets τ ht
  obtain ⟨n,⟨g,ig,err⟩,hn⟩ := ((near τ ht).and
    (Metric.tendsto_nhds.mp avg (ε/2) (half_pos he))).exists
  rw [Real.dist_eq] at hn
  have iw : Integrable (fun x => W (θ n x)) μ :=
    Integrable.of_bound (cont.comp_aestronglyMeasurable (phase.1 n).aestronglyMeasurable)
      B (Eventually.of_forall fun x => bd _)
  have e := cutoff_error hk lip ig iw (fun x => bd _) ms err
  refine ⟨g, (abs_sub_le _ (∫ x, F (W (θ n x)) ∂μ) _).trans ?_⟩
  have t := (e.trans (mul_le_mul_of_nonneg_left
    (add_le_add_right (mul_le_mul_of_nonneg_right hs hb) _) hk)).trans small
  exact (add_le_add t hn.le).trans_eq (add_halves ε)

variable {ι κ J : Type*} [Fintype ι] [Fintype κ] [DecidableEq J]
variable {α : ι → κ → ℕ} {row : ι → J} {φ : ι → ℝ} {T : Set (Ω → ι → ℝ)}

/-- It suffices to produce cutoff jets at nonzero amplitudes and nonzero
frequencies. Each positive-order monomial vanishes at zero frequency. -/
theorem waves_of_cutoffs {K : ℝ} (hk : 0 ≤ K) (zero : (0 : Ω → ι → ℝ) ∈ T)
    (pos : ∀ i, ∃ k, 0 < α i k)
    (data : ∀ (r : J) (a : ℝ) (ξ : κ → ℝ) (δ : ℝ), a ≠ 0 → ξ ≠ 0 →
      ∃ θ : ℕ → Ω → ℝ, ProductPhase μ ν θ ∧
        CutoffJets μ T (fun n x => monomial α row φ r a ξ δ (θ n x))) :
    WaveApproximation μ T K α row φ := by
  intro r a ξ δ F lip ε he
  let W := monomial α row φ r a ξ δ
  by_cases z : a = 0 ∨ ξ = 0
  · have wz (t : ℝ) : W t = 0 := by
      ext i
      obtain ⟨k,hk'⟩ := pos i
      simp only [W,monomial,Pi.zero_apply]
      split
      · rcases z with ha|hξ
        · simp [ha]
        have p : (∏ j, (ξ j)^(α i j)) = 0 :=
          Finset.prod_eq_zero (Finset.mem_univ k) (by simp [hξ, zero_pow hk'.ne'])
        rw [p,mul_zero,zero_mul]
      rfl
    refine ⟨⟨0,zero⟩,?_⟩
    change |(∫ _x, F 0 ∂μ) - (2*π)⁻¹ * ∫ t in (0:ℝ)..2*π, F (W t)| ≤ ε
    simp only [wz, integral_const, probReal_univ, one_mul, intervalIntegral.integral_const,
      sub_zero, smul_eq_mul, inv_mul_cancel_left₀ (by positivity : 2*π ≠ 0),
      sub_self,abs_zero,he.le]
  obtain ⟨ha,hξ⟩ := not_or.mp z
  obtain ⟨θ,p,c⟩ := data r a ξ δ ha hξ
  have cont : Continuous W := by
    apply continuous_pi
    intro i
    simp only [W,monomial]
    split <;> fun_prop
  have per : Function.Periodic W (2*π) := by
    intro t
    ext i
    simp only [W,monomial]
    rw [show t + 2*π + δ + φ i = t + δ + φ i + 2*π by ring, cos_add_two_pi]
  exact cutoff_observable p cont per c hk lip he

/-- The measure used for the actual waves, Lebesgue measure on the open cube. -/
def waveCube (d : ℕ) : Measure (Fin d → ℝ) :=
  volume.restrict (univ.pi fun _ => Ioo 0 1)

theorem waveCube_pi (d : ℕ) : waveCube d = Measure.pi (fun _ : Fin d => unitAxis) := by
  rw [waveCube, volume_pi, Measure.restrict_pi_pi]
  simp_rw [restrict_Ioo_eq_restrict_Ioc]
  rfl

instance waveCube_probability (d : ℕ) : IsProbabilityMeasure (waveCube d) := by
  rw [waveCube_pi]
  infer_instance

/-- The exact anisotropic phase of the cutoff cosines. -/
def cubePhase {d : ℕ} (lam ξ : Fin d → ℝ) (n : ℕ) (x : Fin d → ℝ) : ℝ :=
  ∑ k, (n : ℝ)^(lam k) * ξ k * x k

/-- Split off a coordinate where the frequency is nonzero, without any
restriction on its sign or on the relative sizes of the positive weights. -/
theorem cube_product_phase {d : ℕ} {lam ξ : Fin (d+1) → ℝ} (hlam : ∀ k, 0 < lam k)
    (hξ : ξ ≠ 0) :
    ProductPhase (waveCube (d+1)) (waveCube d) (cubePhase lam ξ) := by
  obtain ⟨i,hi⟩ : ∃ i, ξ i ≠ 0 := by
    by_contra! h
    exact hξ (funext h)
  let b (n : ℕ) (k : Fin (d+1)) := (n : ℝ)^(lam k) * ξ k
  let p := (MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) i).symm
  have mp : MeasurePreserving p (unitAxis.prod (waveCube d)) (waveCube (d+1)) := by
    rw [waveCube_pi,waveCube_pi]
    exact (measurePreserving_piFinSuccAbove (fun _ => unitAxis) i).symm
  refine ⟨?_,p,mp,(fun n => b n i),?_,(fun n y => ∑ k, b n (i.succAbove k) * y k),?_,?_⟩
  · intro n
    exact Finset.measurable_sum _ fun k _ => measurable_const.mul (measurable_pi_apply k)
  · have h := ((tendsto_rpow_atTop (hlam i)).comp
      (tendsto_natCast_atTop_atTop (R := ℝ))).atTop_mul_const (abs_pos.mpr hi)
    apply h.congr'
    filter_upwards with n
    simp only [b, Function.comp_apply, abs_mul,
      abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) (lam i))]
  · intro n
    exact Finset.measurable_sum _ fun k _ => measurable_const.mul (measurable_pi_apply k)
  intro n
  filter_upwards with z
  change (∑ k, b n k * i.insertNth (α := fun _ => ℝ) z.1 z.2 k) = _
  rw [Fin.sum_univ_succAbove _ i]
  simp only [Fin.insertNth_apply_same,Fin.insertNth_apply_succAbove]

/-- The wave law on the open cube follows from the cutoff-jet estimate
alone, the zero test and the positivity of the orders and weights. -/
theorem cube_wave_approximation {d : ℕ} {lam : Fin (d+1) → ℝ}
    {α : ι → Fin (d+1) → ℕ} {T : Set ((Fin (d+1) → ℝ) → ι → ℝ)} {K : ℝ}
    (hk : 0 ≤ K) (hlam : ∀ k, 0 < lam k) (zero : (0 : (Fin (d+1) → ℝ) → ι → ℝ) ∈ T)
    (pos : ∀ i, ∃ k, 0 < α i k)
    (jets : ∀ (r : J) (a : ℝ) (ξ : Fin (d+1) → ℝ) (δ : ℝ), a ≠ 0 → ξ ≠ 0 →
      CutoffJets (waveCube (d+1)) T
        (fun n x => monomial α row φ r a ξ δ (cubePhase lam ξ n x))) :
    WaveApproximation (waveCube (d+1)) T K α row φ := by
  apply waves_of_cutoffs (ν := waveCube d) hk zero pos
  intro r a ξ δ ha hξ
  exact ⟨cubePhase lam ξ, cube_product_phase hlam hξ, jets r a ξ δ ha hξ⟩

open scoped ContDiff

private theorem cube_compact (d : ℕ) :
    IsCompact (univ.pi (fun _ : Fin d => Icc (0:ℝ) 1)) :=
  isCompact_univ_pi fun _ => isCompact_Icc

private theorem cube_subset (d : ℕ) : univ.pi (fun _ : Fin d => Ioo (0:ℝ) 1) ⊆
    univ.pi (fun _ : Fin d => Icc (0:ℝ) 1) := pi_mono fun _ _ => Ioo_subset_Icc_self

/-- Select a smooth compactly supported cutoff with boundary loss as small
as desired, before the frequency in the oscillation is chosen. -/
theorem smooth_cube_cutoff (d : ℕ) {ρ : ℝ} (hr : 0 < ρ) :
    ∃ χ : (Fin d → ℝ) → ℝ, ContDiff ℝ ∞ χ ∧ HasCompactSupport χ ∧
      tsupport χ ⊆ univ.pi (fun _ => Ioo 0 1) ∧ (∀ x, χ x ∈ Icc 0 1) ∧
      ∃ S, MeasurableSet S ∧ (waveCube d).real S ≤ ρ ∧
        ∀ᵐ x ∂waveCube d, x ∉ S → χ x = 1 := by
  let Q := univ.pi (fun _ : Fin d => Ioo (0:ℝ) 1)
  have hQ : IsOpen Q := isOpen_set_pi finite_univ (fun _ _ => isOpen_Ioo)
  obtain ⟨C,hC,cc,hρ⟩ := hQ.measurableSet.exists_isCompact_sdiff_lt
    (measure_ne_top (waveCube d) Q) (ENNReal.ofReal_ne_zero_iff.mpr hr)
  obtain ⟨U,ho,hu,hc⟩ := normal_exists_closure_subset cc.isClosed hQ hC
  obtain ⟨χ,sm,rng,supp,one⟩ := exists_contDiff_support_eq_eq_one_iff (n := ⊤)
    ho cc.isClosed hu
  have sub : tsupport χ ⊆ Q := by rwa [tsupport,supp]
  have compact : HasCompactSupport χ :=
    (cube_compact d).of_isClosed_subset isClosed_closure (sub.trans (cube_subset d))
  refine ⟨χ,sm,compact,sub,fun x => rng (mem_range_self x),Q \ C,
    hQ.measurableSet.diff cc.measurableSet,?_,?_⟩
  · exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hρ.le).trans_eq (ENNReal.toReal_ofReal hr.le)
  have full : ∀ᵐ x ∂waveCube d, x ∈ Q := ae_restrict_mem hQ.measurableSet
  filter_upwards [full] with x hx
  intro out
  exact (one x).mp (by by_contra hn; exact out ⟨hx,hn⟩)

/-- Pointwise smooth jet estimate. For every fixed smooth cutoff supported
inside the cube, its model wave is realised up to C/n^s by continuous test
jets. The power and constant may depend on the cutoff. This is where the
differentiation of the concrete differential operators enters. -/
def SmoothResidual {d : ℕ} (T : Set ((Fin d → ℝ) → E)) (w : ℕ → (Fin d → ℝ) → E) : Prop :=
  ∀ χ : (Fin d → ℝ) → ℝ, ContDiff ℝ ∞ χ → HasCompactSupport χ →
    tsupport χ ⊆ univ.pi (fun _ => Ioo 0 1) → (∀ x, χ x ∈ Icc 0 1) →
    ∃ C s : ℝ, 0 < s ∧ ∀ᶠ n : ℕ in atTop, ∃ g : T, Continuous g.val ∧
      ∀ x, ‖g.val x - χ x • w n x‖ ≤ C / (n : ℝ)^s

theorem SmoothResidual.cutoffs {d : ℕ} {T : Set ((Fin d → ℝ) → E)}
    {w : ℕ → (Fin d → ℝ) → E} (h : SmoothResidual T w) :
    CutoffJets (waveCube d) T w := by
  intro ρ hr
  obtain ⟨χ,sm,cp,sub,rng,S,ms,hs,one⟩ := smooth_cube_cutoff d hr
  refine ⟨S,χ,ms,hs,?_⟩
  obtain ⟨C,s,hp,jets⟩ := h χ sm cp sub rng
  have decay : Tendsto (fun n : ℕ => C / (n : ℝ)^s) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop ((tendsto_rpow_atTop hp).comp tendsto_natCast_atTop_atTop)
  intro τ ht
  filter_upwards [jets,decay.eventually_lt_const ht] with n hn small
  obtain ⟨g,cg,bd⟩ := hn
  refine ⟨g,?_,?_⟩
  · exact (cg.continuousOn.integrableOn_compact (μ := volume) (cube_compact d)).mono_set
      (cube_subset d)
  filter_upwards [one] with x hx
  exact ⟨(rng x).1,(rng x).2,hx,(bd x).trans small.le⟩

end Reduction
