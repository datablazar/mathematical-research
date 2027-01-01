import Tests

/-! Assign positive integer weights separating all distinct multi-indices
from a finite array, without any parity condition or an external choice
of scores. At each step the next digit is smaller than the new base. -/
open Finset Real MeasureTheory
noncomputable section
namespace Reduction
variable {ι κ J : Type*} [Fintype ι] [Fintype κ]
variable (α : ι → κ → ℕ)

private theorem digits {a b c d N : ℕ} (ha : a < N) (hb : b < N)
    (eq : a+N*c = b+N*d) : c = d ∧ a = b := by
  rcases lt_trichotomy c d with h|rfl|h
  · have h' := Nat.mul_le_mul_left N h
    rw [Nat.mul_succ] at h'
    omega
  · exact ⟨rfl,by omega⟩
  have h' := Nat.mul_le_mul_left N h
  rw [Nat.mul_succ] at h'
  omega

omit [Fintype κ] in
private theorem weights (s : Finset κ) :
    ∃ w : κ → ℕ, (∀ k, 0 < w k) ∧
      ∀ i j, (∑ k ∈ s, w k * α i k) = (∑ k ∈ s, w k * α j k) →
        ∀ k ∈ s, α i k = α j k := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨fun _ => 1, fun _ => Nat.one_pos,by simp⟩
  | @insert c s hc ih =>
    obtain ⟨w,hw,sep⟩ := ih
    let N := (∑ i, α i c)+1
    have bd (i : ι) : α i c < N := Nat.lt_succ_of_le
      (single_le_sum (f:=fun j => α j c) (fun _ _ => Nat.zero_le _) (mem_univ i))
    let u (k : κ) := if k=c then 1 else N*w k
    have hp (k : κ) : 0 < u k := by
      unfold u; split
      · exact Nat.one_pos
      exact Nat.mul_pos (Nat.succ_pos _) (hw k)
    have place (i : ι) : (∑ k ∈ insert c s, u k * α i k) =
        α i c + N * ∑ k ∈ s, w k * α i k := by
      rw [sum_insert hc, show u c=1 by simp [u],one_mul,mul_sum]
      congr 1
      apply sum_congr rfl
      intro k hk
      have ne : k ≠ c := by rintro rfl; contradiction
      simp [u,ne,mul_assoc]
    refine ⟨u,hp,?_⟩
    intro i j eq k hk
    rw [place i,place j] at eq
    obtain ⟨rest,same⟩ := digits (bd i) (bd j) eq
    rcases mem_insert.mp hk with rfl|h
    · exact same
    exact sep i j rest _ h

theorem separating_weights :
    ∃ w : κ → ℕ, (∀ k, 0 < w k) ∧
      ∀ i j, (∑ k, w k * α i k) = (∑ k, w k * α j k) → α i = α j := by
  obtain ⟨w,h,sep⟩ := weights α univ
  exact ⟨w,h,fun i j e => funext fun k => sep i j e k (mem_univ _)⟩

variable [DecidableEq J] (row : ι → J) (φ : ι → ℝ)

/-- A wave in a single row, with a common shift and arbitrary coordinate phases. -/
def monomial (r : J) (a : ℝ) (ξ : κ → ℝ) (δ θ : ℝ) (j : ι) : ℝ :=
  if row j = r then a * (∏ k, (ξ k)^(α j k)) * cos (θ+δ+φ j) else 0

/-- Symmetric form of the circle inequalities. -/
def Circles (f : (ι → ℝ) → ℝ) : Prop :=
  ∀ (r : J) (a : ℝ) (ξ : κ → ℝ) (δ : ℝ) (x : ι → ℝ),
    0 ≤ ∫ θ in (0:ℝ)..2*π, gap f x (monomial α row φ r a ξ δ θ)

variable {α row φ} {K : ℝ} {f : (ι → ℝ) → ℝ}
theorem circle_minorant (distinct : Function.Injective (fun i => (row i,α i))) (hK : 0 ≤ K)
    (hf : Regular f K) (hw : Circles α row φ f) :
    ∃ ℓ : (ι → ℝ) →ₗ[ℝ] ℝ, ∀ x, ℓ x ≤ f x := by
  obtain ⟨w,_,sep⟩ := separating_weights α
  let d (i : ι) := ∑ k, w k * α i k
  have hd : Function.Injective (fun i => (row i,d i)) := by
    intro i j h
    have a : row i = row j := congrArg Prod.fst h
    have b : d i = d j := congrArg Prod.snd h
    exact distinct (Prod.ext a (sep i j b))
  apply rotation_minorant (φ:=φ) hd hK hf
  intro i t a _ x
  have eq : packet row d φ i t a =
      monomial α row φ (row i) (t/a^(d i)) (fun k => a^(w k)) (-(φ i)) := by
    ext θ j
    unfold packet monomial
    split
    · simp only [← pow_mul,Finset.prod_pow_eq_pow_sum]
      rw [show θ + -φ i + φ j = θ+(φ j-φ i) by ring]
      unfold d
      ring
    rfl
  rw [eq]
  exact hw _ _ _ _ _

theorem circle_positivity {V : (ι → ℝ) → ℝ}
    (distinct : Function.Injective (fun i => (row i,α i))) (hK : 0 ≤ K)
    (hf : Regular f K) (hw : Circles α row φ f)
    (below : ∀ x, f x ≤ V x) (even : ∀ x, V (-x) = V x) (x : ι → ℝ) : 0 ≤ V x := by
  obtain ⟨ℓ,H⟩ := circle_minorant distinct hK hf hw
  have m := (H (-x)).trans (below (-x))
  rw [map_neg,even] at m
  linarith only [m,(H x).trans (below x)]

end Reduction
#print axioms Reduction.separating_weights
#print axioms Reduction.circle_minorant
#print axioms Reduction.circle_positivity
