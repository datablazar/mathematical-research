import SupportCorners
import SupportMean
import SupportPositive
import SupportUnit
import ThreeCorners

/-!
# Endpoint support under the mean condition

The specified group of additions is a finite set A. The observed records
are its complement. Both endpoints use the same data and the same box,
but are allowed different attaining completions.
-/
noncomputable section
namespace PearsonSupport
open PearsonFace
variable {T : Type} [Fintype T] [DecidableEq T]
variable {D E : Intervals T} {A : Finset T} {x y : T → ℝ} {r : ℝ}

omit [Fintype T] [DecidableEq T] in
theorem Two.card (ht : Two A x y) : (A.image fun i => (x i,y i)).card ≤ 2 := by
  by_contra! h
  obtain ⟨_,_,_,a,b,c,e,f,g⟩ := Finset.two_lt_card_iff.mp h
  obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp a
  obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp b
  obtain ⟨l,hl,rfl⟩ := Finset.mem_image.mp c
  exact (ht i hi j hj l hl).elim e (fun z => z.elim f g)

theorem mean_max (hd : Shared D A) (he : Shared E A)
    (mx : MeanInside D A) (my : MeanInside E A) (hm : IsGreatest (values D E) r) :
    ∃ u v, D.Allows u ∧ E.Allows v ∧ pearson u v = r ∧ Two A u v := by
  obtain ⟨x,y,hx,hy,rfl⟩ := hm.1
  rcases le_or_gt (pearson x y) 0 with hr | hr
  · obtain ⟨u,v,hu,hv,eq,corner,_,_⟩ := nonpositive_support hd he hx hy hm hr
    have h : IsGreatest (values D E) (pearson u v) := eq.symm ▸ hm
    exact ⟨u,v,hu,hv,eq,mean_corners hd he mx my hu hv h (eq.trans_le hr) corner⟩
  have le : pearson x y ^ 2 ≤ 1 := K_cauchy x y hx.scatter hy.scatter
  rcases le.eq_or_lt with one | small
  · have h : pearson x y = 1 := by nlinarith only [one, hr]
    obtain ⟨u,v,hu,hv,eq,rep,_⟩ := unit_support hd he hx hy h
    exact ⟨u,v,hu,hv,eq.trans h.symm, fun i hi j hj _ _ => Or.inl (rep i hi j hj)⟩
  exact ⟨x,y,hx,hy,rfl,(positive_support hd he hx hy hm hr small).2.2⟩

/-- For a common rectangle, the mean condition implies attainment
using at most two distinct added records, for either endpoint. -/
theorem mean_endpoint (hd : Shared D A) (he : Shared E A)
    (mx : MeanInside D A) (my : MeanInside E A)
    (hm : IsGreatest (values D E) r ∨ IsLeast (values D E) r) :
    ∃ u v, D.Allows u ∧ E.Allows v ∧ pearson u v = r ∧
      (A.image fun i => (u i,v i)).card ≤ 2 := by
  rcases hm with hm | hm
  · obtain ⟨u,v,hu,hv,eq,t⟩ := mean_max hd he mx my hm
    exact ⟨u,v,hu,hv,eq,t.card⟩
  have sh : Shared E.reflect A := by
    intro i hi j hj
    obtain ⟨lo,up⟩ := he i hi j hj
    exact ⟨congrArg Neg.neg up,congrArg Neg.neg lo⟩
  have inside : MeanInside E.reflect A := by
    intro w hw i hi
    have h := my (-w) ((E.reflect_iff _).mp (by simpa)) i hi
    simp only [Pi.neg_apply, Finset.sum_neg_distrib] at h
    simp only [Intervals.reflect, Rat.cast_neg, mul_neg]
    constructor <;> linarith
  obtain ⟨u,v,hu,hv,eq,t⟩ := mean_max hd sh mx inside (least_reflect hm)
  have tw : Two A u (-v) := by
    intro i hi j hj l hl
    simpa [Prod.mk.injEq] using t i hi j hj l hl
  exact ⟨u,-v,hu,(E.reflect_iff _).mp (by simpa), by rw [pearson_neg, eq, neg_neg], tw.card⟩

/-- Ordinary retained means imply the cleared inequality used above. -/
theorem recorded_mean (input : T → ℝ) (hfix : ∀ j ∈ Aᶜ,
    (D.lo j : ℝ) = input j ∧ (D.hi j : ℝ) = input j)
    (hn : 0 < Aᶜ.card)
    (hmean : ∀ i ∈ A, (∑ j ∈ Aᶜ, input j) / (Aᶜ.card : ℝ) ∈
        Set.Icc (D.lo i : ℝ) (D.hi i : ℝ)) : MeanInside D A := by
  intro x hx i hi
  have eq : ∑ j ∈ Aᶜ, x j = ∑ j ∈ Aᶜ, input j := by
    refine Finset.sum_congr rfl (fun j hj => ?_)
    obtain ⟨l,u⟩ := hfix j hj
    have h := hx j
    rw [l,u] at h
    exact le_antisymm h.2 h.1
  have pos : (0:ℝ) < Aᶜ.card := by exact_mod_cast hn
  rw [eq, mul_comm, mul_comm (Aᶜ.card : ℝ)]
  exact ⟨(le_div_iff₀ pos).mp (hmean i hi).1, (div_le_iff₀ pos).mp (hmean i hi).2⟩

/-- At least two retained rows and three distinct additions force five
records even without a common rectangle or any optimality requirement. -/
theorem minimum_five (hobs : ∃ i ∈ Aᶜ, ∃ j ∈ Aᶜ, x i ≠ x j)
    (hthree : 2 < (A.image fun i => (x i,y i)).card) : 5 ≤ Fintype.card T := by
  obtain ⟨i,hi,j,hj,hij⟩ := hobs
  have a : 2 < A.card := lt_of_lt_of_le hthree Finset.card_image_le
  have b : 1 < Aᶜ.card := by
    by_contra! h
    exact hij (congrArg x (Finset.card_le_one.mp h i hi j hj))
  rw [← Finset.card_add_card_compl A]
  omega

end PearsonSupport
