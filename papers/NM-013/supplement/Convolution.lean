import LocalMass
import Mathlib.MeasureTheory.Group.Convolution

/-! A positive lower mass bound for a convolution. No moment or
regularity assumption on the independent remainder is needed. -/
open MeasureTheory Set
open scoped ENNReal
noncomputable section
namespace Concentration

private theorem positive_interval (ν : Measure ℝ) [IsProbabilityMeasure ν] :
    ∃ n : ℕ, ν (Icc (-(n:ℝ)) n) ≠ 0 := by
  by_contra! hn
  have e : (⋃ n : ℕ, Icc (-(n:ℝ)) n) = univ := by
    apply eq_univ_of_forall
    intro x
    obtain ⟨n,h⟩ := exists_nat_gt |x|
    exact mem_iUnion.mpr ⟨n,abs_le.mp h.le⟩
  have h := measure_iUnion_null hn
  rw [e,measure_univ] at h
  exact one_ne_zero h

theorem localMass_conv {q ν : Measure ℝ} [IsProbabilityMeasure q] [IsProbabilityMeasure ν]
    {f : ℝ → ℝ} (hq : q = volume.withDensity (fun x => ENNReal.ofReal (f x)))
    (hf : Continuous f) (hp : ∀ x, 0 < f x) :
    ∃ c : ℝ, 0 < c ∧ LocalMass (q.conv ν) c := by
  obtain ⟨n,hn⟩ := positive_interval ν
  let E := Icc (-(n:ℝ)) n
  have hE : 0 < ν.real E := ENNReal.toReal_pos hn (measure_ne_top _ _)
  obtain ⟨z,_,hz⟩ := (isCompact_Icc (a := -3-(n:ℝ)) (b := 3+n)).exists_isMinOn
    ⟨0,by constructor <;> linarith [Nat.cast_nonneg (α := ℝ) n]⟩ hf.continuousOn
  refine ⟨f z * ν.real E, mul_pos (hp z) hE, ?_⟩
  intro a b ha hab hb
  let S := (fun p : ℝ × ℝ => p.1 + p.2) ⁻¹' Icc a b
  have m : Measurable (fun p : ℝ × ℝ => p.1 + p.2) := by fun_prop
  have h : ENNReal.ofReal (f z) * ENNReal.ofReal (b-a) * ν E ≤ (q.conv ν) (Icc a b) := by
    rw [Measure.conv,Measure.map_apply m measurableSet_Icc,
      Measure.prod_apply_symm (measurableSet_Icc.preimage m)]
    calc
      _ = ∫⁻ _ in E, ENNReal.ofReal (f z) * ENNReal.ofReal (b-a) ∂ν := by
        rw [lintegral_const,Measure.restrict_apply_univ]
      _ ≤ ∫⁻ y in E, q ((fun x => (x,y)) ⁻¹' S) ∂ν := by
        apply setLIntegral_mono' measurableSet_Icc
        intro y hy
        have e : ((fun x => (x,y)) ⁻¹' S) = Icc (a-y) (b-y) := by
          ext x
          exact and_congr sub_le_iff_le_add.symm le_sub_iff_add_le.symm
        rw [e,hq,withDensity_apply _ measurableSet_Icc]
        have lb : (∫⁻ _ in Icc (a-y) (b-y), ENNReal.ofReal (f z)) ≤
            ∫⁻ x in Icc (a-y) (b-y), ENNReal.ofReal (f x) := by
          apply setLIntegral_mono' measurableSet_Icc
          intro x hx
          exact ENNReal.ofReal_le_ofReal (hz (show x ∈ Icc (-3-(n:ℝ)) (3+n) from
            ⟨by linarith [hx.1,hy.2], by linarith [hx.2,hy.1]⟩))
        rwa [lintegral_const,Measure.restrict_apply_univ,Real.volume_Icc,
          sub_sub_sub_cancel_right] at lb
      _ ≤ _ := lintegral_mono' Measure.restrict_le_self (fun _ => le_rfl)
  have h' := ENNReal.toReal_mono (measure_ne_top _ _) h
  rw [ENNReal.toReal_mul,ENNReal.toReal_mul,ENNReal.toReal_ofReal (hp z).le,
    ENNReal.toReal_ofReal (sub_nonneg.mpr hab)] at h'
  rw [mul_right_comm]
  exact h'

end Concentration
#print axioms Concentration.localMass_conv
