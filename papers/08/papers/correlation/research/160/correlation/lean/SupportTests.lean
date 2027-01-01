import Locations

/-! Empty widths, the difference between a boundary point and a corner,
and a check that the mean assumption cannot be dropped. -/
namespace PearsonSupport
open PearsonFace

variable {T : Type} [Fintype T] [DecidableEq T] {D E : Intervals T}
    {A : Finset T} {x y : T → ℝ}

theorem segment (hd : Shared D A) (he : Shared E A)
    (hx : D.Allows x) (hy : E.Allows y)
    (hm : IsGreatest (values D E) (pearson x y)) (hr : 0 < pearson x y)
    (ht : pearson x y ^ 2 < 1)
    (hseg : ∀ i ∈ A, D.lo i = D.hi i ∨ E.lo i = E.hi i) : One A x y := by
  have hs := (positive_support hd he hx hy hm hr ht).2.1
  intro i hi j hj
  by_contra hne
  have hpos := hs i hi j hj hne
  rcases hseg i hi with h | h
  · obtain ⟨h₁,h₂⟩ := hd i hi j hj
    have hxy : x i = x j := by
      have hx' := hx i
      rw [h] at hx'
      have hx'' := hx j
      rw [← h₁, ← h₂, h] at hx''
      exact (le_antisymm hx'.2 hx'.1).trans (le_antisymm hx''.2 hx''.1).symm
    simp [hxy] at hpos
  · obtain ⟨h₁,h₂⟩ := he i hi j hj
    have hxy : y i = y j := by
      have hy' := hy i
      rw [h] at hy'
      have hy'' := hy j
      rw [← h₁, ← h₂, h] at hy''
      exact (le_antisymm hy'.2 hy'.1).trans (le_antisymm hy''.2 hy''.1).symm
    simp [hxy] at hpos

end PearsonSupport

namespace PearsonSupport.Tests
open PearsonFace
noncomputable section

-- Two old records on the positive diagonal. Two additions in [0,2] × [1/2,3/2].
-- The line enters in the relative interior of a side, and contains none of the corners.
def D : Intervals (Fin 4) where
  lo := ![0,2,0,0]
  hi := ![0,2,2,2]
  valid i := by fin_cases i <;> norm_num
  fixed := ⟨0, 1, rfl, rfl, by norm_num⟩
def E : Intervals (Fin 4) where
  lo := ![0,2,1/2,1/2]
  hi := ![0,2,3/2,3/2]
  valid i := by fin_cases i <;> norm_num
  fixed := ⟨0, 1, rfl, rfl, by norm_num⟩
def A : Finset (Fin 4) := {2,3}
theorem boundary_fit : ∃ u v, D.Allows u ∧ E.Allows v ∧ pearson u v = 1 ∧ One A u v ∧ Boundary D E A u v := by
  let x : Fin 4 → ℝ := ![0,2,3/4,5/4]
  have hx : D.Allows x := by intro i; fin_cases i <;> norm_num [D,x]
  have hy : E.Allows x := by intro i; fin_cases i <;> norm_num [E,x]
  have hd : Shared D A := by simp [Shared,D,A]
  have he : Shared E A := by simp [Shared,E,A]
  apply unit_support hd he hx hy
  rw [pearson, ratio, Real.sqrt_mul_self hx.scatter.le, div_self hx.scatter.ne']

theorem no_single_corner_fit : ¬ ∃ u v, D.Allows u ∧ E.Allows v ∧ pearson u v = 1 ∧ One A u v ∧ Corners D E A u v := by
  rintro ⟨u,v,hx,hy,hr,ho,hc⟩
  have h0 := hx 0
  have h1 := hx 1
  have g0 := hy 0
  have g1 := hy 1
  have he := hc 2 (by decide)
  have hh := ho 3 (by decide) 2 (by decide)
  norm_num [D,E,Edge] at h0 h1 g0 g1 he hh
  have h0' := le_antisymm h0.2 h0.1
  have h1' := le_antisymm h1.2 h1.1
  have g0' := le_antisymm g0.2 g0.1
  have g1' := le_antisymm g1.2 g1.1
  have hsq : pearson u v ^ 2 = 1 := by rw [hr, one_pow]
  have pos := mul_pos hx.scatter hy.scatter
  rw [pearson, ratio, div_pow, Real.sq_sqrt pos.le, div_eq_iff pos.ne'] at hsq
  rcases he with ⟨hu|hu,hv|hv⟩ <;>
    norm_num [K_formula,Fin.sum_univ_succ,h0',h1',g0',g1',hh.1,hh.2,hu,hv] at hsq

end
end PearsonSupport.Tests

namespace PearsonCorners
open PearsonFace PearsonSupport
noncomputable section

def added : Finset (Fin 5) := {2,3,4}

theorem three_required {x y : Column} (hx : D.Allows x) (hy : E.Allows y)
    (hm : pearson x y = -101/126) :
    2 < (added.image fun i => (x i,y i)).card := by
  have perm := (maximizing_iff hx hy).mp hm
  have mem (p : ℝ × ℝ) (hp : p ∈ corners) :
      p ∈ added.image fun i => (x i,y i) := by
    have h := perm.mem_iff.mpr hp
    simp [additions] at h
    simp [added, h]
  exact Finset.two_lt_card_iff.mpr ⟨(0,0),(0,1),(1,1),
    mem _ (by simp [corners]),mem _ (by simp [corners]),mem _ (by simp [corners]),
    by norm_num, by norm_num, by norm_num⟩

/-- The sharp example violates the mean hypothesis. -/
theorem mean_essential : ¬ (MeanInside D added ∧ MeanInside E added) := by
  rintro ⟨hd,he⟩
  have sd : Shared D added := by simp [Shared,D,added]
  have se : Shared E added := by simp [Shared,E,added]
  obtain ⟨u,v,hu,hv,hm,bound⟩ := mean_endpoint sd se hd he (Or.inl maximum)
  exact (three_required hu hv hm).not_ge bound

end
end PearsonCorners
