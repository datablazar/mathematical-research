module
public import BlueSkies.CoverageScalesFinite

/-! The arbitrary-dimension guarantee. A positive exact gap proves
strictness at every finite table for w ≥ 3. Positive-length examples
already rule out each strictly smaller uniform miss bound. -/
@[expose] public section
noncomputable section
namespace BlueSkies.CoverageScales
open Finset Duality Laws
open scoped Classical

variable {d w a M : ℕ} {L : ℝ}

def slope (w a : ℕ) := (w:ℝ) + 2*((a:ℝ)-2)

def limitRate (d w a : ℕ) := 2*((a:ℝ)-1)/(d*slope w a)

theorem slope_pos (sz : Size d w a) : 0 < slope w a := by
  have h : (2:ℝ) ≤ a := by exact_mod_cast sz.lower
  have g : (a:ℝ) ≤ w := by exact_mod_cast sz.bounds.1
  unfold slope
  linarith

theorem V_pos (sz : Size d w a) : 0 < V w a := by
  have h : (2:ℝ) ≤ a := by exact_mod_cast sz.lower
  have g : (w:ℝ) ≤ a+1 := by exact_mod_cast sz.bounds.2.2
  unfold V
  linarith

theorem slope_D (d w a M : ℕ) : D d w a M = d*(slope w a * Z a M + 2) := by
  unfold D H slope
  ring

theorem Z_lower (ha : 2 ≤ a) (M : ℕ) : (M:ℝ) ≤ Z a M := by
  have h : (2:ℝ) ≤ a := by exact_mod_cast ha
  have he : (∑ _ : Fin M, (1:ℝ)) ≤ ∑ i : Fin M, W a i :=
    sum_le_sum fun i _ => one_le_pow₀ (show 1 ≤ (a:ℝ)-1 by linarith)
  simpa [Z] using he

/-- The two regimes share the same exact finite-size correction. -/
theorem gap_identity (sz : Size d w a) (M : ℕ) :
    (limitRate d w a - rate d w a M) * (D d w a M * slope w a) = V w a := by
  have hd : (3:ℝ) ≤ d := by exact_mod_cast sz.dim
  have hp : 0 < (d:ℝ) * slope w a := mul_pos (by linarith) (slope_pos sz)
  have h : limitRate d w a * (D d w a M * slope w a) =
      (2*((a:ℝ)-1)) * (slope w a * Z a M + 2) := by
    rw [slope_D,show (d*(slope w a * Z a M + 2) : ℝ)*slope w a =
        d*slope w a*(slope w a * Z a M + 2) by ring,
        ← mul_assoc,limitRate,div_mul_cancel₀ _ hp.ne']
  rw [sub_mul,h,← mul_assoc (rate d w a M),rate,div_mul_cancel₀ _ (D_pos sz M).ne']
  unfold slope T H V
  ring

theorem strict_rate (sz : Size d w a) (M : ℕ) : rate d w a M < limitRate d w a := by
  have e : 0 < (limitRate d w a - rate d w a M) * (D d w a M * slope w a) := by
    rw [gap_identity sz]
    exact V_pos sz
  exact sub_pos.mp (pos_of_mul_pos_left e (mul_pos (D_pos sz M) (slope_pos sz)).le)

theorem near_limit (sz : Size d w a) (h : L < limitRate d w a) :
    ∃ M : ℕ, L < rate d w a M := by
  let δ := limitRate d w a - L
  have hp : 0 < δ := sub_pos.mpr h
  have hd : (3:ℝ) ≤ d := by exact_mod_cast sz.dim
  have hd0 : (0:ℝ) < d := by linarith
  have hs := slope_pos sz
  have den := mul_pos hp (mul_pos (mul_pos hd0 hs) hs)
  obtain ⟨M,hM⟩ := exists_nat_gt (V w a / (δ * (d*slope w a*slope w a)))
  have e : (limitRate d w a - rate d w a M) * (D d w a M * slope w a) <
      δ * (D d w a M * slope w a) := by
    rw [gap_identity sz,slope_D]
    calc
      _ < M * (δ * (d*slope w a*slope w a)) := (div_lt_iff₀ den).mp hM
      _ = δ * (d * (slope w a * M) * slope w a) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left
          ((mul_le_mul_of_nonneg_left (Z_lower sz.lower M) hs.le).trans
            (le_add_of_nonneg_right (by norm_num))) hd0.le) hs.le) hp.le
  have g := lt_of_mul_lt_mul_right e (mul_pos (D_pos sz M) hs).le
  unfold δ at g
  exact ⟨M,by linarith⟩

theorem limit_proper (ha : 2 ≤ a) (hw : w = a+1) :
    limitRate d w a = 2/(3*(d:ℝ)) := by
  subst w
  unfold limitRate slope
  rw [Nat.cast_add,Nat.cast_one]
  have hi : a ≠ 1 := by omega
  have hn : (a:ℝ)-1 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hi)
  rw [show (d:ℝ) * ((a:ℝ)+1+2*((a:ℝ)-2)) = 3*d*((a:ℝ)-1) by ring]
  exact mul_div_mul_right _ _ hn

theorem limit_full (d : ℕ) :
    limitRate d d d = 2*((d:ℝ)-1)/(d*(3*(d:ℝ)-4)) := by
  unfold limitRate slope
  rw [show (d:ℝ)+2*((d:ℝ)-2) = 3*(d:ℝ)-4 by ring]


def dimensionRate (d w : ℕ) : ℝ :=
  if w = 2 then 1/(2*(d:ℝ))
  else if w < d then 2/(3*(d:ℝ)) else 2*((d:ℝ)-1)/(d*(3*(d:ℝ)-4))

theorem size_exists (hd : 3 ≤ d) (hw : 3 ≤ w) (hwd : w ≤ d) : ∃ a, Size d w a := by
  rcases lt_or_eq_of_le hwd with h|rfl
  · exact ⟨w-1,hd,by omega,.inl ⟨by omega,h⟩⟩
  · exact ⟨w,full_size hd⟩

theorem size_rate (sz : Size d w a) : dimensionRate d w = limitRate d w a := by
  have lo := sz.lower
  have dim := sz.dim
  rcases sz.shape with ⟨hw,lt⟩|⟨hw,hd⟩
  · rw [dimensionRate,ite_eq_right (by omega : w ≠ 2),ite_eq_left lt,limit_proper lo hw]
  · subst w
    subst a
    rw [dimensionRate,ite_eq_right (by omega : d ≠ 2),ite_eq_right (lt_irrefl _),limit_full]

variable [NeZero d]

theorem strict_dimension {R : Type} [Fintype R] {B : Table R d}
    (hd : 3 ≤ d) (hw : 3 ≤ w) (hwd : w ≤ d)
    (hc : B.Local) (hb : ∀ r, (B.E r).card ≤ w) :
    ∃ L < dimensionRate d w, B.Admits L := by
  obtain ⟨a,sz⟩ := size_exists hd hw hwd
  exact ⟨_,(strict_rate sz B.levelCount).trans_eq (size_rate sz).symm,Table.finite_bound sz hc hb⟩

theorem dimension_bound {R : Type} [Fintype R] {B : Table R d}
    (hd : 3 ≤ d) (hw : 2 ≤ w) (hwd : w ≤ d)
    (hc : B.Local) (hb : ∀ r, (B.E r).card ≤ w) :
    B.Admits (dimensionRate d w) := by
  by_cases eq : w = 2
  · subst w
    rw [dimensionRate,ite_eq_left rfl]
    exact Table.two_bound hd hc hb
  obtain ⟨_,lt,h⟩ := strict_dimension hd (by omega : 3 ≤ w) hwd hc hb
  exact h.mono lt.le

/-- The bound is sharp even if every observed interval has positive
length. The witness has no more than d rows per level plus d anchors. -/
theorem dimension_obstruction (hd : 3 ≤ d) (hw : 2 ≤ w) (hwd : w ≤ d)
    (hl : L < dimensionRate d w) :
    ∃ (M : ℕ) (B : Table (Draw d M) d), B.Local ∧ ¬ B.Fit ∧
      (∀ r i, i ∈ B.E r → B.l r i < B.u r i) ∧ (∀ r, (B.E r).card ≤ w) ∧
      B.levelCount = M ∧ ¬ B.Admits L := by
  by_cases eq : w = 2
  · subst w
    rw [dimensionRate,ite_eq_left rfl] at hl
    obtain ⟨B,hc,nf,hp,b,opt⟩ := sharp_two hd
    have hb (r) := (b r).le
    exact ⟨0,B,hc,nf,hp,hb,Table.no_levels_two hd hc hb,fun h => hl.not_ge (opt.2 h)⟩
  obtain ⟨a,sz⟩ := size_exists hd (by omega : 3 ≤ w) hwd
  rw [size_rate sz] at hl
  obtain ⟨M,hm⟩ := near_limit sz hl
  obtain ⟨B,C,hc,nf,hp,hb,count,opt⟩ := sharp_tables sz M
  exact ⟨M,B,hc,nf,hp,hb,(Table.count_cycle C).trans count,fun h => hm.not_ge (opt.2 h)⟩

def UniformCapacity (d w : ℕ) (L : ℝ) :=
  ∀ (R : Type) [Fintype R] (B : Table R d), B.Local →
    (∀ r, (B.E r).card ≤ w) → B.Admits L

theorem dimension_optimum (hd : 3 ≤ d) (hw : 2 ≤ w) (hwd : w ≤ d) :
    IsLeast {L | UniformCapacity d w L} (dimensionRate d w) := by
  refine ⟨fun _ _ _ hc hb => dimension_bound hd hw hwd hc hb,?_⟩
  intro L h
  by_contra! lt
  obtain ⟨M,B,hc,_,_,hb,_,bad⟩ := dimension_obstruction hd hw hwd lt
  exact bad (h _ B hc hb)

end BlueSkies.CoverageScales

namespace BlueSkies.CoverageScales
open Finset Duality Laws
open scoped Classical

variable {R : Type} {d w a M : ℕ} {B : Table R d} {L : ℝ}

namespace Table

def Covers (B : Table R d) (q : ℝ) : Prop :=
  q ≤ 1 ∧ ∃ (I : Type) (_ : Fintype I) (μ : Law I) (z : I → R → ℝ) (y : I → Fin d → ℝ),
    ∀ r i, i ∈ B.E r → q ≤ prob μ (fun x => B.inside r i (z x r) (y x))

def Q (B : Table R d) : ℝ := sSup {q | B.Covers q}

theorem complement {I : Type} [Fintype I] (μ : Law I) (z : I → R → ℝ)
    (y : I → Fin d → ℝ) (r : R) (i : Fin d) (hi : i ∈ B.E r) :
    prob μ (fun x => B.miss r i (z x r) (y x)) +
      prob μ (fun x => B.inside r i (z x r) (y x)) = 1 := by
  unfold prob
  rw [← sum_add_distrib,← μ.ok.2]
  apply sum_congr rfl
  intro x _
  by_cases h : B.inside r i (z x r) (y x) <;> simp [miss,hi,h,bit]

theorem covers_iff : B.Covers (1-L) ↔ 0 ≤ L ∧ B.Admits L := by
  constructor
  · rintro ⟨hl,I,inst,μ,z,y,h⟩
    have nn : 0 ≤ L := by linarith
    refine ⟨nn,I,inst,μ,z,y,fun r i => ?_⟩
    by_cases hi : i ∈ B.E r
    · linarith [complement μ z y r i hi,h r i hi]
    simpa [prob,miss,hi,bit] using nn
  · rintro ⟨hl,I,inst,μ,z,y,h⟩
    refine ⟨by linarith,I,inst,μ,z,y,fun r i hi => ?_⟩
    linarith [complement μ z y r i hi,h r i]

/-- A minimax argument on realised finite patterns proves actual
attainment for every finite table, including empty tables. -/
theorem least_exists [Fintype R] [NeZero d] (B : Table R d) :
    ∃ L, IsLeast {L | 0 ≤ L ∧ B.Admits L} L := by
  rcases isEmpty_or_nonempty R with em|ne
  · have fit : B.Fit := ⟨fun _ => 0,fun _ => 0,fun r => isEmptyElim r⟩
    exact ⟨0,⟨le_rfl,fit_admits fit le_rfl⟩,fun _ h => h.1⟩
  let V := (R → ℝ) × (Fin d → ℝ)
  let P (v : V) (e : R × Fin d) := B.miss e.1 e.2 (v.1 e.1) v.2
  let I := {A : Finset (R × Fin d) // ∃ v, ∀ j, j ∈ A ↔ P v j}
  let pat (v : V) : I := ⟨univ.filter (P v),v,fun _ => by simp⟩
  have : Nonempty I := ⟨pat (fun _ => 0,fun _ => 0)⟩
  let C (i : I) (e : R × Fin d) := bit (e ∈ i.val)
  obtain ⟨p,hp,q,hq,he⟩ := simplex_minimax C
  let v (i : I) := ∑ e, q e * C i e
  obtain ⟨u,_,hu⟩ := exists_min_image univ v univ_nonempty
  choose w hw using fun i : I => i.property
  refine ⟨v u,⟨sum_nonneg fun e _ => mul_nonneg (hq.1 e) (nn _),
    I,inferInstance,⟨p,hp⟩,fun i => (w i).1,fun i => (w i).2,?_⟩,?_⟩
  · intro r i
    change (∑ k, p k * bit (P (w k) (r,i))) ≤ _
    simpa only [v,C,hw] using he (r,i) u
  · rintro K ⟨_,X,inst,μ,z,y,h⟩
    let A (x : X) (e : R × Fin d) := bit (P (z x,y x) e)
    have min (x : X) : v u ≤ ∑ e, q e * A x e := by
      simpa [v,C,pat,A] using hu (pat (z x,y x)) (mem_univ _)
    calc
      _ = ∑ x, μ.p x * v u := (mean_const μ _).symm
      _ ≤ value A μ.p q := Laws.compare μ min
      _ = _ := swap A μ.p q
      _ ≤ ∑ e, q e * K :=
        sum_le_sum fun e _ => mul_le_mul_of_nonneg_left (h e.1 e.2) (hq.1 e)
      _ = K := by rw [← sum_mul,hq.2,one_mul]

theorem coverage_max [Fintype R] [NeZero d] (B : Table R d) :
    IsGreatest {q | B.Covers q} B.Q := by
  obtain ⟨L,hL⟩ := B.least_exists
  have h : IsGreatest {q | B.Covers q} (1-L) := by
    refine ⟨covers_iff.mpr hL.1,?_⟩
    intro q hq
    have e : B.Covers (1-(1-q)) := by simpa using (show B.Covers q from hq)
    linarith [show L ≤ 1-q from hL.2 (covers_iff.mp e)]
  unfold Q
  rwa [h.csSup_eq]

theorem bound_Q [Fintype R] [NeZero d] (hl : 0 ≤ L) (h : B.Admits L) : 1-L ≤ B.Q :=
  B.coverage_max.2 (covers_iff.mpr ⟨hl,h⟩)

theorem optimum_Q [Fintype R] [NeZero d] (hl : 0 ≤ L)
    (h : IsLeast {t | B.Admits t} L) : B.Q = 1-L := by
  have e : B.Covers (1-(1-B.Q)) := by simpa using (show B.Covers B.Q from B.coverage_max.1)
  exact le_antisymm (by linarith [show L ≤ 1-B.Q from h.2 (covers_iff.mp e).2])
    (bound_Q hl h.1)

end Table
end BlueSkies.CoverageScales

namespace BlueSkies.CoverageScales
open Finset Duality Laws
open scoped Classical

variable {d w a : ℕ} [NeZero d]

/-- Either allow point intervals or require all lengths to be positive.
The predicate on M selects exact scale counts or permits all of them. -/
def values (d w : ℕ) [NeZero d] (positive : Bool) (accept : ℕ → Prop) : Set ℝ :=
  {q | ∃ (R : Type) (_ : Fintype R) (B : Table R d), B.Local ∧
    (∀ r, (B.E r).card ≤ w) ∧ (positive = true → ∀ r i, i ∈ B.E r → B.l r i < B.u r i) ∧
    accept B.levelCount ∧ B.Q = q}

theorem finite_minimum (sz : Size d w a) (M : ℕ) (positive : Bool) :
    IsLeast (values d w positive (fun n => n=M)) (1-rate d w a M) := by
  have hp : 0 ≤ rate d w a M := (div_pos (T_pos sz.lower) (D_pos sz M)).le
  constructor
  · obtain ⟨B,C,hc,_,hl,hw,hm,opt⟩ := sharp_tables sz M
    exact ⟨_,inferInstance,B,hc,hw,fun _ => hl,(Table.count_cycle C).trans hm,
      Table.optimum_Q hp opt⟩
  · rintro _ ⟨R,inst,B,hc,hw,_,hm,rfl⟩
    exact Table.bound_Q hp ((finite_optimum sz M).1 R B hc hw hm)

theorem two_minimum (hd : 3 ≤ d) (positive : Bool) :
    IsLeast (values d 2 positive (fun _ => True)) (1-1/(2*(d:ℝ))) := by
  have hp : 0 ≤ 1/(2*(d:ℝ)) := div_nonneg zero_le_one (mul_nonneg (by norm_num) (Nat.cast_nonneg _))
  constructor
  · obtain ⟨B,hc,_,hl,hw,opt⟩ := sharp_two hd
    exact ⟨_,inferInstance,B,hc,fun r => (hw r).le,fun _ => hl,trivial,Table.optimum_Q hp opt⟩
  · rintro _ ⟨R,inst,B,hc,hw,_,_,rfl⟩
    exact Table.bound_Q hp (Table.two_bound hd hc hw)

theorem dimension_strict (hd : 3 ≤ d) (hw : 3 ≤ w) (hwd : w ≤ d) (positive : Bool) :
    ∀ q ∈ values d w positive (fun _ => True), 1 - dimensionRate d w < q := by
  rintro _ ⟨R,inst,B,hc,hb,_,_,rfl⟩
  obtain ⟨a,sz⟩ := size_exists hd hw hwd
  have h := Table.bound_Q (div_pos (T_pos sz.lower) (D_pos sz _)).le
    (Table.finite_bound sz hc hb)
  change 1 - rate d w a B.levelCount ≤ B.Q at h
  rw [size_rate sz]
  exact lt_of_lt_of_le (sub_lt_sub_left (strict_rate sz _) _) h

/-- Infima of actual maximal marginal coverage probabilities. For w ≥ 3
each finite table does strictly better. At w = 2 the minimum is attained. -/
theorem dimension_infimum (hd : 3 ≤ d) (hw : 2 ≤ w) (hwd : w ≤ d) (positive : Bool) :
    IsGLB (values d w positive (fun _ => True)) (1-dimensionRate d w) := by
  by_cases he : w=2
  · subst w
    rw [dimensionRate,ite_eq_left rfl]
    exact (two_minimum hd positive).isGLB
  have hw3 : 3 ≤ w := by omega
  refine ⟨fun _ h => (dimension_strict hd hw3 hwd positive _ h).le,?_⟩
  intro q hq
  by_contra! bad
  obtain ⟨a,sz⟩ := size_exists hd hw3 hwd
  rw [size_rate sz] at bad
  obtain ⟨M,hM⟩ := near_limit sz (show 1-q < limitRate d w a by linarith)
  obtain ⟨R,inst,B,hc,hb,hp,_,hq'⟩ := (finite_minimum sz M positive).1
  have le : q ≤ 1 - rate d w a M := hq ⟨R,inst,B,hc,hb,hp,trivial,hq'⟩
  linarith

end BlueSkies.CoverageScales
