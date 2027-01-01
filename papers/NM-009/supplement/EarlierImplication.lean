import Envelope
import Submean

/-! Conditional check of an inference from the older literature.

T consists of terminal pairs (M,N) on a probability space, with zero start
and N a deterministic sign transform. The bound at the origin is the scalar
analytic martingale estimate, from Bourgain and Davis, Proposition 4.1.
The last two hypotheses are the two signed slice conclusions of Piasecki,
Definition 5 and Lemma 1. Neither published result is formalised here.
All the envelope regularity and the change of variables are checked below.
No step uses Paper 09's explicit counterexample. -/

open MeasureTheory Reduction Separate
noncomputable section
namespace EarlierImplication
abbrev Pair := ℂ × ℂ
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {T : Set (Ω → Pair)} {C : ℝ}

def obstacle (C : ℝ) (p : Pair) : ℝ := C * ‖p.2‖ - ‖p.1‖
def coord (z w : ℂ) : Pair := (z+w,z-w)

private theorem regular (hC : 0 ≤ C) : Regular (obstacle C) (1+C) := by
  constructor
  · intro p q
    have a := (abs_norm_sub_norm_le p.1 q.1).trans (norm_fst_le (p-q))
    have b := (abs_norm_sub_norm_le p.2 q.2).trans (norm_snd_le (p-q))
    have b' := mul_le_mul_of_nonneg_left b hC
    unfold obstacle
    rw [show C * ‖p.2‖ - ‖p.1‖ - (C * ‖q.2‖ - ‖q.1‖) =
      C*(‖p.2‖-‖q.2‖) - (‖p.1‖-‖q.1‖) by ring]
    apply (abs_sub _ _).trans
    rw [abs_mul,abs_of_nonneg hC]
    linarith only [a,b']
  · intro s hs p
    simp only [obstacle,Prod.smul_fst,Prod.smul_snd,norm_smul,
      Real.norm_eq_abs,abs_of_nonneg hs]
    ring

private theorem coord_lip (z w u v : ℂ) :
    ‖coord z w - coord u v‖ ≤ ‖z-u‖ + ‖w-v‖ := by
  change max ‖z+w-(u+v)‖ ‖z-w-(u-v)‖ ≤ _
  rw [show z+w-(u+v)=z-u+(w-v) by ring,show z-w-(u-v)=z-u-(w-v) by ring]
  exact max_le (norm_add_le _ _) (norm_sub_le _ _)

private theorem even (h : EnvelopeData μ T (obstacle C) (1+C))
    (neg : ∀ u ∈ T, -u ∈ T) (p : Pair) :
    envelope μ T (obstacle C) (-p) = envelope μ T (obstacle C) p := by
  have step (x : Pair) : envelope μ T (obstacle C) (-x) ≤ envelope μ T (obstacle C) x := by
    let _ : Nonempty T := ⟨⟨0,h.zero⟩⟩
    apply le_ciInf
    intro u
    have a := envelope_le h (-x) ⟨-u.val,neg _ u.property⟩
    have b (q : Pair) : obstacle C (-q) = obstacle C q := by simp [obstacle]
    simpa only [Pi.neg_apply,← neg_add,b] using a
  exact le_antisymm (step p) (by simpa using step (-p))

private theorem axis (h : EnvelopeData μ T (obstacle C) (1+C)) (x : ℂ) :
    envelope μ T (obstacle C) (x,0) = -‖x‖ := by
  refine le_antisymm (by simpa [obstacle] using envelope_minorant h (x,0)) ?_
  let _ : Nonempty T := ⟨⟨0,h.zero⟩⟩
  apply le_ciInf
  intro u
  have int := h.regular.integrable_shift h.nonneg (h.integrable _ u.property)
  have i0 : Integrable (fun ω => obstacle C (u.val ω)) μ := by simpa using int 0
  have cmp := integral_mono (i0.sub (integrable_const ‖x‖)) (int (x,0)) (by
    intro ω
    change obstacle C (u.val ω) - ‖x‖ ≤ obstacle C ((x,0) + u.val ω)
    simp only [obstacle,Prod.fst_add,Prod.snd_add,zero_add]
    linarith only [norm_add_le x (u.val ω).1])
  simp only [Pi.sub_apply] at cmp
  rw [integral_sub i0 (integrable_const ‖x‖),integral_const,probReal_univ,one_smul] at cmp
  linarith only [cmp,h.mean _ u.property]

def G (μ : Measure Ω) (T : Set (Ω → Pair)) (C : ℝ) (z w : ℂ) :=
  envelope μ T (obstacle C) (coord z w)

theorem result (hC : 0 ≤ C) (zero : (0 : Ω → Pair) ∈ T)
    (integ : ∀ u ∈ T, Integrable u μ)
    (scale : ∀ s : ℝ, ∀ u ∈ T, s • u ∈ T)
    (bound : ∀ u ∈ T, 0 ≤ ∫ ω, obstacle C (u ω) ∂μ)
    (plus : ∀ x y : ℂ, Submean (fun t => envelope μ T (obstacle C) (x+t,y+t)))
    (minus : ∀ x y : ℂ, Submean (fun t => envelope μ T (obstacle C) (x+t,y-t))) :
    (∀ z w u v, |G μ T C z w - G μ T C u v| ≤ (1+C)*(‖z-u‖+‖w-v‖)) ∧
    (∀ z w (t : ℝ), G μ T C (t • z) (t • w) = |t| * G μ T C z w) ∧
    (∀ w, Submean (fun z => G μ T C z w)) ∧
    (∀ z, Submean (fun w => G μ T C z w)) ∧
    (∀ z, G μ T C z z = -2*‖z‖) ∧ G μ T C 1 1 < 0 := by
  have h : EnvelopeData μ T (obstacle C) (1+C) :=
    ⟨zero,integ,fun s _ => scale s,by positivity,regular hC,bound⟩
  have neg (u) (hu : u ∈ T) : -u ∈ T := by simpa using scale (-1) u hu
  have r := regular_envelope h
  have diag (z : ℂ) : G μ T C z z = -2 * ‖z‖ := by
    simp only [G,coord,sub_self,axis h,← two_mul,norm_mul]
    norm_num
  refine ⟨?_,?_,?_,?_,diag,by rw [diag,norm_one]; norm_num⟩
  · intro z w u v
    exact (r.lip _ _).trans (mul_le_mul_of_nonneg_left (coord_lip z w u v) h.nonneg)
  · intro z w t
    have eq : coord (t • z) (t • w) = t • coord z w := by
      simp [coord,smul_add,smul_sub]
    unfold G
    rw [eq]
    rcases le_total 0 t with ht|ht
    · rw [r.hom t ht,abs_of_nonneg ht]
    · rw [abs_of_nonpos ht,← r.hom (-t) (neg_nonneg.mpr ht),neg_smul,even h neg]
  · intro w
    convert plus w (-w) using 1
    ext z
    simp [G,coord,sub_eq_add_neg,add_comm]
  · intro z
    exact minus z z
end EarlierImplication
#check EarlierImplication.result
#print axioms EarlierImplication.result
