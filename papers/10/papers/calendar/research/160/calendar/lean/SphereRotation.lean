module

public import PolarLaw

/-!
# Invariance of the angular probability

A linear isometry takes the open radial sector over a spherical set to the
sector over its image. Euclidean volume preserves these sectors' masses.
The conclusion also covers orientation-reversing isometries.
-/

@[expose] public section
noncomputable section

namespace CalendarLaw

open MeasureTheory
open scoped Pointwise

variable {d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)
local notation "S" => Metric.sphere (0 : E) 1

/-- Restrict a linear isometry to the unit sphere. -/
def onSphere (U : E ≃ₗᵢ[ℝ] E) (x : S) : S :=
  ⟨U x.val, by rw [Metric.mem_sphere, dist_zero_right, U.norm_map, norm_eq_of_mem_sphere]⟩

@[simp]
theorem onSphere_val (U : E ≃ₗᵢ[ℝ] E) (x : S) : (onSphere U x).val = U x.val := rfl

theorem measurable_onSphere (U : E ≃ₗᵢ[ℝ] E) : Measurable (onSphere U) :=
  (U.continuous.measurable.comp measurable_subtypeVal).subtype_mk

private theorem sector_preimage (U : E ≃ₗᵢ[ℝ] E) (A : Set S) :
    Set.Ioo (0 : ℝ) 1 • (Subtype.val '' (onSphere U ⁻¹' A)) =
      U ⁻¹' (Set.Ioo (0 : ℝ) 1 • (Subtype.val '' A)) := by
  ext x
  constructor
  · rintro ⟨r, hr, _, ⟨y, hy, rfl⟩, rfl⟩
    exact ⟨r, hr, U y.val, ⟨onSphere U y, hy, rfl⟩, (U.map_smul r y.val).symm⟩
  · rintro ⟨r, hr, _, ⟨y, hy, rfl⟩, he⟩
    refine ⟨r, hr, U.symm y.val, ⟨onSphere U.symm y, ?_, rfl⟩, ?_⟩
    · have h : onSphere U (onSphere U.symm y) = y := Subtype.ext (U.apply_symm_apply _)
      exact Set.mem_preimage.mpr (h.symm ▸ hy)
    · apply U.injective
      rw [U.map_smul, U.apply_symm_apply]
      exact he

/-- The unit-sphere probability is invariant under every orthogonal map. -/
theorem rotate [NeZero d] (U : E ≃ₗᵢ[ℝ] E) :
    MeasurePreserving (onSphere U) (uniformSphere d) (uniformSphere d) := by
  refine ⟨measurable_onSphere U, ?_⟩
  ext A hA
  rw [Measure.map_apply (measurable_onSphere U) hA]
  unfold uniformSphere
  dsimp only
  rw [smul_apply, smul_apply,
    Measure.toSphere_apply' _ (measurable_onSphere U hA), Measure.toSphere_apply' _ hA,
    sector_preimage, U.measurePreserving.measure_preimage_emb U.toMeasurableEquiv.measurableEmbedding]

end CalendarLaw
