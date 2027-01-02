import Line
import Mathlib.Data.Finset.Max

/-! Discrete scale choice for the anisotropic line argument. The least
crossing is the minimum of the crossing indices of the active coordinates.
The other displacements may have a different law at every scale. -/
open MeasureTheory Set Finset
noncomputable section
namespace Concentration

variable {ι : Type*} [Fintype ι] [Nonempty ι]

def radius (k : ι → ℤ) (w : ι → ℕ) (j : ℤ) : ℝ :=
  univ.sup' univ_nonempty (fun i => |(k i : ℝ)| * ((2:ℝ)^(w i))^j)

theorem radius_formula (k : ι → ℤ) (w : ι → ℕ) (j : ℤ) :
    radius k w j = univ.sup' univ_nonempty
      (fun i => |(k i : ℝ)| * (2:ℝ)^(j*(w i:ℤ))) := by
  unfold radius
  congr 1
  funext i
  rw [mul_comm j, zpow_mul, zpow_natCast]

variable {k : ι → ℤ} {w : ι → ℕ} {Λ : ℕ}

theorem choose_scale (hk : k ≠ 0) (hw : ∀ i, 0 < w i) (hΛ : ∀ i, w i ≤ Λ)
    {t : ℝ} (ht : 0 < t) :
    ∃ j : ℤ, radius k w (j-1) < t ∧ t ≤ radius k w j ∧ radius k w j ≤ (2:ℝ)^Λ*t := by
  classical
  let a := fun i => (2:ℝ)^(w i)
  have big (i : ι) : 1 < a i := one_lt_pow₀ (by norm_num) (hw i).ne'
  have brackets (i : ι) : ∃ n : ℤ, k i ≠ 0 →
      |(k i:ℝ)| * (a i)^n < t ∧ t ≤ |(k i:ℝ)| * (a i)^(n+1) := by
    by_cases hi : k i = 0
    · exact ⟨0,fun h => False.elim (h hi)⟩
    have pos : 0 < |(k i:ℝ)| := abs_pos.mpr (by exact_mod_cast hi)
    obtain ⟨n,lo,up⟩ := exists_mem_Ioc_zpow (div_pos ht pos) (big i)
    exact ⟨n,fun _ => ⟨(lt_div_iff₀' pos).mp lo,(div_le_iff₀' pos).mp up⟩⟩
  choose n hn using brackets
  let active := univ.filter (fun i => k i ≠ 0)
  have has : active.Nonempty := by
    by_contra empty
    apply hk
    funext i
    by_contra h
    exact empty ⟨i,mem_filter.mpr ⟨mem_univ _,h⟩⟩
  obtain ⟨i,hi,first⟩ := active.exists_min_image n has
  have below (l : ι) : |(k l:ℝ)| * (a l)^(n i) < t := by
    by_cases hl : k l = 0
    · simpa [hl] using ht
    have le := first l (mem_filter.mpr ⟨mem_univ _,hl⟩)
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (zpow_le_zpow_right₀ (big l).le le)
      (abs_nonneg _)) (hn l hl).1
  refine ⟨n i+1,?_,?_,?_⟩
  · rw [add_sub_cancel_right]
    unfold radius
    rw [sup'_lt_iff]
    exact fun l _ => below l
  · exact (hn i (mem_filter.mp hi).2).2.trans
      (le_sup' (fun l => |(k l:ℝ)| * (a l)^(n i+1)) (mem_univ i))
  apply sup'_le
  intro l _
  change |(k l:ℝ)| * (a l)^(n i+1) ≤ _
  rw [zpow_add_one₀ (zero_lt_one.trans (big l)).ne',← mul_assoc,mul_comm _ (a l)]
  exact mul_le_mul (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (hΛ l)) (below l).le
    (mul_nonneg (abs_nonneg _) (zpow_nonneg (zero_le_one.trans (big l).le) _)) (by positivity)

def AtScales (M : ℕ) (α : ℝ) (p f : ℝ → ℝ) (k : ι → ℤ) (w : ι → ℕ) : Prop :=
  ∀ j : ℤ, ∃ ν : Measure ℝ, IsProbabilityMeasure ν ∧
    α ≤ ν.real (Icc (-radius k w j) (radius k w j)) ∧
    ∀ t ∈ Icc (1/(M:ℝ)) (1/4), Integrable (integrand M p ν (radius k w j) t) ∧
      (∫ y, integrand M p ν (radius k w j) t y) ≤ f t

variable {M : ℕ} {p f : ℝ → ℝ} {B c α : ℝ}

theorem covers_scales (hk : k ≠ 0) (hw : ∀ i, 0 < w i) (hΛ : ∀ i, w i ≤ Λ)
    (hm : 0 < M) (hs : AtScales M α p f k w) : Covers M ((2:ℝ)^Λ) α p f := by
  intro t ht
  obtain ⟨j,_,lo,hi⟩ := choose_scale hk hw hΛ
    ((show 0 < 1/(M:ℝ) by positivity).trans_le ht.1)
  obtain ⟨ν,prob,mass,avg⟩ := hs j
  exact ⟨radius k w j,ν,prob,lo,hi,mass,avg t ht⟩

theorem anisotropic_log (hk : k ≠ 0) (hw : ∀ i, 0 < w i) (hΛ : ∀ i, w i ≤ Λ)
    (hm : 4 ≤ M) (hc : 0 < c) (ha : 0 < α) (cont : Continuous p)
    (range : ∀ z, 0 ≤ p z ∧ p z ≤ B) (low : ∀ z, |z| ≤ 3 → c ≤ p z)
    (hs : AtScales M α p f k w) (int : IntervalIntegrable f volume (1/(M:ℝ)) (1/4)) :
    (α*c/(2:ℝ)^Λ) * Real.log ((M:ℝ)/4) ≤ ∫ t in (1/(M:ℝ))..(1/4), f t :=
  line_log hm hc ha (by positivity) cont range low (covers_scales hk hw hΛ (by omega) hs) int

end Concentration
#print axioms Concentration.choose_scale
#print axioms Concentration.anisotropic_log
