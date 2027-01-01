import Cramer
import Vertex
import Normalise
import Mathlib.Data.Fintype.Perm
import Mathlib.Order.ConditionallyCompleteLattice.Finset

/-! The finite formula for the threshold and the degree bound in Section 5.
The difference table is in the original coordinate order. Permutations
relabel its columns. We take the infimum of the union of the nonempty
cost sets over the finitely many orders. Passing to their upper closure
does not change that infimum. No existence of strictly positive
minimising weights is needed. -/

open Polynomial Matrix Finset
noncomputable section
namespace Division.Parameter
open First Minors

variable {n : ℕ} {κ : Type*} [Fintype κ]

/-- Test all admissible scales, including the last one, in a fixed order. -/
def ordered (a : κ → Fin (n+1) → ℤ) : Set ℝ :=
  {t | ∃ w : Fin (n+1) → ℝ, Antitone w ∧ (∀ i, 0 < w i) ∧
     ∀ k i, Admissible (a k) i → Q (a k) w i ≤ t}

private theorem nonpos {x y : ℝ} (h : Real.sign x = Real.sign y)
    (hx : x ≤ 0) : y ≤ 0 := by
  by_contra! hy
  rw [Real.sign_of_pos hy] at h
  rcases hx.eq_or_lt with e | neg
  · rw [e,Real.sign_zero] at h
    exact zero_ne_one h
  rw [Real.sign_of_neg neg] at h
  linarith

theorem ordered_signs (hn : 1 ≤ n) (a : κ → Fin (n+1) → ℤ) :
    ∃ P : Finset ℚ[X], (∀ p ∈ P, p.natDegree ≤ n) ∧ SignDetermined (ordered a) P := by
  classical
  obtain ⟨A,b,L,hA,hb,hL,low,reduce⟩ := normalise a
  obtain ⟨P,deg,signs⟩ := cramer_signs A b hA hb
  refine ⟨L ∪ P,?_,?_⟩
  · intro p hp
    rcases mem_union.mp hp with h | h
    · exact (hL p h).trans hn
    simpa using deg p h
  have move : ∀ x y : ℝ, (∀ p ∈ L ∪ P, Real.sign (aeval x p) = Real.sign (aeval y p)) →
      x ∈ ordered a → y ∈ ordered a := by
    intro x y s h
    obtain ⟨last,feas⟩ := (reduce x).mp h
    have atx := vertex (A.map (aeval x)) (fun i => aeval x (b i)) feas (low x)
    obtain ⟨z,hz,_⟩ := (signs x y (fun p hp => s p (mem_union_right _ hp))).mp atx
    exact (reduce y).mpr ⟨fun p hp => nonpos (s p (mem_union_left _ hp)) (last p hp),z,hz⟩
  exact fun x y s => ⟨move x y s,move y x (fun p hp => (s p hp).symm)⟩

def reorder (a : κ → Fin (n+1) → ℤ) (σ : Equiv.Perm (Fin (n+1))) :
    κ → Fin (n+1) → ℤ := fun k j => a k (σ j)

def feasible (a : κ → Fin (n+1) → ℤ) : Set ℝ :=
  {t | ∃ σ, t ∈ ordered (reorder a σ)}

theorem finite_signs (hn : 1 ≤ n) (a : κ → Fin (n+1) → ℤ) :
    ∃ P : Finset ℚ[X], (∀ p ∈ P, p.natDegree ≤ n) ∧ SignDetermined (feasible a) P := by
  classical
  choose P degree signs using fun σ => ordered_signs hn (reorder a σ)
  refine ⟨univ.biUnion P,?_,?_⟩
  · intro p hp
    obtain ⟨σ,_,h⟩ := mem_biUnion.mp hp
    exact degree _ _ h
  intro x y h
  exact exists_congr (fun σ => signs σ x y (fun p hp =>
    h p (mem_biUnion.mpr ⟨σ,mem_univ _,hp⟩)))

def scales (a : κ → Fin (n+1) → ℤ) : Finset (κ × Fin (n+1)) := by
  classical
  exact univ.filter (fun ki => Admissible (a ki.1) ki.2)

theorem scale_mem {a : κ → Fin (n+1) → ℤ} {k : κ} {i : Fin (n+1)} :
    (k,i) ∈ scales a ↔ Admissible (a k) i := by
  classical
  simp [scales]

private theorem at_zero (a : κ → Fin (n+1) → ℤ) (k : κ) : (k,0) ∈ scales a :=
  scale_mem.mpr (fun j hj => False.elim ((not_lt.mpr (Fin.zero_le j)) hj))

variable [Nonempty κ]

private theorem exists_scale (a : κ → Fin (n+1) → ℤ) : (scales a).Nonempty := by
  obtain ⟨k⟩ := ‹Nonempty κ›
  exact ⟨_,at_zero a k⟩

def cost (a : κ → Fin (n+1) → ℤ) (w : Fin (n+1) → ℝ) : ℝ :=
  (scales a).sup' (exists_scale a) (fun ki => Q (a ki.1) w ki.2)

theorem cost_le {a : κ → Fin (n+1) → ℤ} {w : Fin (n+1) → ℝ} {t : ℝ} :
    cost a w ≤ t ↔ ∀ k i, Admissible (a k) i → Q (a k) w i ≤ t := by
  rw [cost, sup'_le_iff]
  exact ⟨fun h k i hi => h (k,i) (scale_mem.mpr hi),
    fun h ⟨k,i⟩ hi => h k i (scale_mem.mp hi)⟩

def values (a : κ → Fin (n+1) → ℤ) : Set ℝ :=
  {z | ∃ σ w, Antitone w ∧ (∀ i, 0 < w i) ∧ cost (reorder a σ) w = z}

/-- The infimum of the finite maxima, with arbitrary positive ordered
weights including ties. Use this formula when there is no divisor. -/
def tau (a : κ → Fin (n+1) → ℤ) : ℝ := sInf (values a)

theorem feasible_iff {a : κ → Fin (n+1) → ℤ} {t : ℝ} :
    t ∈ feasible a ↔ ∃ z ∈ values a, z ≤ t := by
  constructor
  · rintro ⟨σ,w,ord,pos,h⟩
    exact ⟨_,⟨σ,w,ord,pos,rfl⟩,cost_le.mpr h⟩
  rintro ⟨z,⟨σ,w,ord,pos,rfl⟩,hz⟩
  exact ⟨σ,w,ord,pos,cost_le.mp hz⟩

theorem nonempty (a : κ → Fin (n+1) → ℤ) : (values a).Nonempty :=
  ⟨_,Equiv.refl _,fun _ => 1,fun _ _ _ => le_rfl,fun _ => zero_lt_one,rfl⟩

theorem bounded (a : κ → Fin (n+1) → ℤ) : BddBelow (feasible a) := by
  obtain ⟨k⟩ := ‹Nonempty κ›
  refine ⟨-∑ j, |(a k j : ℝ)|,?_⟩
  rintro t ⟨σ,w,ord,pos,h⟩
  apply le_trans _ (h k 0 (scale_mem.mp (at_zero _ k)))
  have z : Iio (0 : Fin (n+1)) = ∅ := by ext j; simp
  have u : Ici (0 : Fin (n+1)) = univ := by ext j; simp
  rw [Q, Delta, z, sum_empty, zero_add, u, ← Equiv.sum_comp σ (fun j => |(a k j : ℝ)|),
    ← sum_neg_distrib]
  apply sum_le_sum
  intro j _
  change -|(a k (σ j) : ℝ)| ≤ (a k (σ j) : ℝ) * (w j / w 0)
  have hr := div_nonneg (pos j).le (pos 0).le
  have hl : w j / w 0 ≤ 1 := (div_le_one (pos 0)).mpr (ord (Fin.zero_le j))
  exact (neg_le_neg (mul_le_of_le_one_right (abs_nonneg _) hl)).trans
    (by rw [← neg_mul]; exact mul_le_mul_of_nonneg_right (neg_abs_le _) hr)

theorem threshold_inf (a : κ → Fin (n+1) → ℤ) : tau a = sInf (feasible a) := by
  have sub : values a ⊆ feasible a := fun z hz => feasible_iff.mpr ⟨z,hz,le_rfl⟩
  apply le_antisymm
  · apply le_csInf ((nonempty a).mono sub)
    intro t ht
    obtain ⟨z,hz,hzt⟩ := feasible_iff.mp ht
    exact (csInf_le ((bounded a).mono sub) hz).trans hzt
  apply le_csInf (nonempty a)
  exact fun z hz => csInf_le (bounded a) (sub hz)

/-- Section 5, upper bound for every finite nonempty list of integer
differences in dimension n+1 ≥ 2. The arithmetic statement needs no
further sign condition on the entries. -/
theorem degree (hn : 1 ≤ n) (a : κ → Fin (n+1) → ℤ) :
    IsAlgebraic ℚ (tau a) ∧ (minpoly ℚ (tau a)).natDegree ≤ n := by
  rw [threshold_inf]
  obtain ⟨P,bound,test⟩ := finite_signs hn a
  obtain ⟨z,hz⟩ := nonempty a
  exact infimum_degree ⟨z,feasible_iff.mpr ⟨z,hz,le_rfl⟩⟩ (bounded a) test bound

end Division.Parameter
#print axioms Division.Parameter.finite_signs
#print axioms Division.Parameter.threshold_inf
#print axioms Division.Parameter.degree
