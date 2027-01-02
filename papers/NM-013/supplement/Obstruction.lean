import Modes
import DyadicLaw

/-! The lower bound along a frequency line in the cosine subspace.
For each sufficiently large degree the proof supplies a constrained
real polynomial with unit integrated norm. -/
open MeasureTheory ProbabilityTheory Real Finset
open scoped ENNReal
noncomputable section
namespace Concentration

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {X : ℕ → Ω → ℝ} {q γ η : Measure ℝ} [IsProbabilityMeasure γ] [IsProbabilityMeasure η]
  {f : ℝ → ℝ}
  {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι] {k : ι → ℤ} {w : ι → ℕ}
  {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  {v : H} {W : H → ℝ} {G : Type*} [AddCommGroup G] [Module ℝ G]
  {A : (ι → ℤ) → H →ₗ[ℝ] G}

theorem line_obstruction (hx : ∀ n, MeasurePreserving (X n) P q)
    (hi : Integrable id q) (ind : iIndepFun X P) (law : q = γ.conv η)
    (hγ : γ = volume.withDensity (fun x => ENNReal.ofReal (f x)))
    (hf : Continuous f) (hp : ∀ x, 0 < f x)
    (hk : k ≠ 0) (hw : ∀ i, 0 < w i) (hv : ‖v‖ = 1) (hW : 0 < W v)
    (along : ∀ m : ℤ, m ≠ 0 → A (m • k) v = 0) (b : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, (8 * univ.sup (fun i => (k i).natAbs))^2 ≤ N →
      ∃ U ∈ cosines A N,
      (∫ x, ‖U x‖ ∂iid ι circle) = 1 ∧
      C * log (N:ℝ) ≤
        ∫ x, observedMax (P.map (dyadic X)) w W b U x ∂iid ι circle := by
  let K := univ.sup (fun i => (k i).natAbs)
  have bound (i : ι) : (k i).natAbs ≤ K :=
    le_sup (f := fun j => (k j).natAbs) (mem_univ i)
  have pos : 0 < K := by
    obtain ⟨i,hi⟩ := Function.ne_iff.mp hk
    exact (Int.natAbs_pos.mpr hi).trans_le (bound i)
  have hl (i : ι) : w i ≤ univ.sup w := le_sup (mem_univ i)
  obtain ⟨c,hc,all⟩ := dyadic_log hx hi ind law hγ hf hp hk hw hl hv hW b
  refine ⟨c/2,by positivity,?_⟩
  intro N hn
  obtain ⟨hm,lg⟩ := degree_log pos hn
  obtain ⟨one,lower⟩ := all (N/K) hm
  refine ⟨lineField (N/K) k v, line_in_cosines along bound (Nat.div_mul_le_self N K),
    one,le_trans ?_ lower⟩
  linarith only [mul_le_mul_of_nonneg_left lg hc.le]

end Concentration
#print axioms Concentration.line_obstruction
