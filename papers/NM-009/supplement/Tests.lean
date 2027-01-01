import Cosine
import Coordinates

/-! Rotate the phase to put a cosine in the highest unresolved coordinate.
All earlier coordinates disappear exactly, before taking any limits. -/
open Set MeasureTheory Real
noncomputable section
namespace Reduction
variable {ι J : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq J]
variable (row : ι → J) (d : ι → ℕ) (φ : ι → ℝ)

def packet (i : ι) (t a θ : ℝ) (j : ι) : ℝ :=
  if row j = row i then a^(d j)/a^(d i)*(t*cos (θ+(φ j-φ i))) else 0

def packets : Set (ℝ → ι → ℝ) :=
  {u | ∃ (i : ι) (t a : ℝ), 1 ≤ a ∧ u = packet row d φ i t a}

def period : Measure ℝ := volume.restrict (Ioc (0:ℝ) (2*π))

omit [Fintype ι] [DecidableEq ι] in
theorem packet_cont (i : ι) (t a : ℝ) : Continuous (packet row d φ i t a) := by
  apply continuous_pi
  intro j
  simp only [packet]
  split <;> fun_prop

def Rotations (f : (ι → ℝ) → ℝ) : Prop :=
  ∀ (i : ι) (t a : ℝ), 1 ≤ a → ∀ x : ι → ℝ,
    0 ≤ ∫ θ in (0:ℝ)..2*π, gap f x (packet row d φ i t a θ)

variable {row d φ} {K : ℝ} {f : (ι → ℝ) → ℝ}

omit [DecidableEq ι] in
theorem pass_iff (hf : Continuous f) :
    Pass period (packets row d φ) f ↔ Rotations row d φ f := by
  have pos : 0 ≤ 2*π := by positivity
  constructor
  · intro hw i t a ha x
    rw [intervalIntegral.integral_of_le pos]
    exact (hw _ ⟨i,t,a,ha,rfl⟩ x).2
  rintro hw _ ⟨i,t,a,ha,rfl⟩ x
  have c := packet_cont row d φ i t a
  have hc : Continuous (fun θ => gap f x (packet row d φ i t a θ)) := by
    unfold gap; fun_prop
  have h := hw i t a ha x
  rw [intervalIntegral.integral_of_le pos] at h
  exact ⟨hc.integrableOn_Icc.mono_set Ioc_subset_Icc_self,h⟩

private theorem shrink {a t ε : ℝ} {m n : ℕ} (ha : 1 ≤ a) (he : 0 < ε)
    (hb : |t| ≤ ε*a) (hm : m<n) (s : ℝ) : |a^m/a^n*(t*cos s)| ≤ ε := by
  have ha' : 0 < a := by linarith only [ha]
  rw [abs_mul,abs_of_pos (show 0 < a^m/a^n by positivity),div_mul_eq_mul_div]
  apply (div_le_iff₀ (by positivity : 0 < a^n)).mpr
  have ht : |t*cos s| ≤ ε*a := by
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (abs_cos_le_one _)).trans hb
  calc
    _ ≤ a^m * (ε*a) := mul_le_mul_of_nonneg_left ht (by positivity)
    _ = ε * a^(m+1) := by rw [pow_succ]; ring
    _ ≤ ε * a^n := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ ha hm) he.le

theorem packet_line (hd : Function.Injective (fun i => (row i,d i))) (hK : 0 ≤ K)
    (hf : Regular f K) (hw : Rotations row d φ f)
    (S : Finset ι) (hp : Flat f (removed S)) (i : ι) (hi : i ∈ S)
    (top : ∀ j ∈ S, d j ≤ d i) : Line f (axis i) := by
  have cf := hf.continuous hK
  apply cosine_line cf
  intro x t
  let V (θ : ℝ) := (t*cos θ) • axis i
  let D (θ : ℝ) := gap f x (V θ)
  have cD : Continuous D := by unfold D V gap; fun_prop
  let I := ∫ θ in (0:ℝ)..2*π, D θ
  change 0 ≤ I
  by_contra! bad
  let ε := -I/(2*π*(2*K)+1)
  have ep : 0 < ε := div_pos (neg_pos.mpr bad) (by positivity)
  let a := max 1 (|t|/ε)
  have ha : 1 ≤ a := le_max_left _ _
  have ap : 0 < a := zero_lt_one.trans_le ha
  have hb : |t| ≤ ε*a := (div_le_iff₀' ep).mp (le_max_right _ _)
  let u := packet row d φ i t a
  have hu : Continuous u := packet_cont _ _ _ _ _ _
  have point (θ : ℝ) : gap f x (u θ) ≤ D θ + 2*K*ε := by
    let p : ι → ℝ := fun j => if j ∈ S then 0 else u θ j
    have h : p ∈ removed S := fun j hj => ite_eq_left hj
    rw [gap_flat hf hp x _ p h]
    have small : ‖u θ - p - V θ‖ ≤ ε := by
      apply (pi_norm_le_iff_of_nonneg ep.le).mpr
      intro j
      by_cases eq : j=i
      · subst j
        simp [p,hi,V,u,packet,axis,div_self (pow_ne_zero (d i) ap.ne'),ep.le]
      by_cases hj : j ∈ S
      · simp only [p,hj,ite_true,Pi.sub_apply,sub_zero,V,Pi.smul_apply,axis,eq,
          ite_false,smul_eq_mul,mul_zero,Real.norm_eq_abs,u,packet]
        split
        · next r =>
            have ne : d j ≠ d i := fun e => eq (hd (Prod.ext r e))
            exact shrink ha ep hb (lt_of_le_of_ne (top j hj) ne) _
        simpa using ep.le
      simp [p,hj,V,axis,eq,ep.le]
    have b := (gap_lip hf x (u θ-p) (V θ)).trans
      (mul_le_mul_of_nonneg_left small (show 0 ≤ 2*K by positivity))
    exact sub_le_iff_le_add'.mp (abs_le.mp b).2
  have hu' : Continuous (fun θ => gap f x (u θ)) := by unfold gap; fun_prop
  have upper := intervalIntegral.integral_mono_on (μ:=volume)
    (show (0:ℝ) ≤ 2*π by positivity) (hu'.intervalIntegrable _ _)
    ((cD.add (continuous_const (y:=2*K*ε))).intervalIntegrable _ _) (fun θ _ => point θ)
  have test := (hw i t a ha x).trans upper
  simp only [Pi.add_apply] at test
  rw [intervalIntegral.integral_add (cD.intervalIntegrable _ _) intervalIntegrable_const,
      intervalIntegral.integral_const,sub_zero,smul_eq_mul] at test
  have h : ε*(2*π*(2*K)+1) = -I := div_mul_cancel₀ _ (by positivity)
  change 0 ≤ I + 2*π*(2*K*ε) at test
  linarith only [test,h,ep]


omit [DecidableEq ι] in
theorem rotation_minorant (hd : Function.Injective (fun i => (row i,d i))) (hK : 0 ≤ K)
    (hf : Regular f K) (hw : Rotations row d φ f) :
    ∃ ℓ : (ι → ℝ) →ₗ[ℝ] ℝ, ∀ x, ℓ x ≤ f x := by
  classical
  have hi : ∀ u ∈ packets row d φ, Integrable u period := by
    rintro _ ⟨i,t,a,_,rfl⟩
    exact (packet_cont row d φ i t a).integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have step (S : Finset ι) (g : (ι → ℝ) → ℝ) (hg : Regular g K)
      (hgw : Pass period (packets row d φ) g) (hp : Flat g (removed S)) :
      ∃ ℓ : (ι → ℝ) →ₗ[ℝ] ℝ, ∀ x, ℓ x ≤ g x := by
    induction S using Finset.strongInductionOn generalizing g with
    | _ S ih =>
      rcases S.eq_empty_or_nonempty with rfl|hs
      · rw [show removed (∅ : Finset ι) = ⊤ by
              apply top_unique; intro x _ j hj; simp at hj] at hp
        obtain ⟨ℓ,hℓ⟩ := flat_linear hg hp
        exact ⟨ℓ,fun x => (hℓ x).le⟩
      obtain ⟨i,mem,top⟩ := S.exists_max_image d hs
      have line := packet_line hd hK hg ((pass_iff (hg.continuous hK)).mp hgw) S hp i mem top
      have nxt := flat_reduce hg line hp
      rw [← erase S i] at nxt
      obtain ⟨ℓ,below⟩ := ih (S.erase i) (Finset.erase_ssubset mem) _
        (regular_reduce hg line) (pass_reduce hi hg hgw line) nxt
      exact ⟨ℓ,fun x => (below x).trans (minorant hg line x)⟩
  apply step Finset.univ f hf ((pass_iff (hf.continuous hK)).mpr hw)
  intro v hv x
  have eq : v = 0 := funext fun i => hv i (Finset.mem_univ _)
  rw [eq,at_zero hf,add_zero,add_zero]

end Reduction
#print axioms Reduction.packet_line
#print axioms Reduction.rotation_minorant
