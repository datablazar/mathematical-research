module
public import BlueSkies.CoverageNextCycleUpper

/-! Two explicit finite envelopes sandwich the best denominator
correction. At fixed odd dimension and positive residue distance all
admissible sequences have the same normalised limit. -/
@[expose] public section
noncomputable section
namespace BlueSkies.CoverageScales.Triples.OddCycle
open Finset Duality Laws
open scoped Classical

variable {d p k s : ℕ} [NeZero d] {J : Type} [Fintype J]

open Filter Topology

def corrections (d p k s : ℕ) [NeZero d] : Set ℝ :=
  {y | 0 < 2*(d:ℝ)-centre d p k s + y ∧
    ∀ (R : Type) [Fintype R] (B : Table R d), Fintype.card R ≤ d+rows d p k s →
    (∀ i, (B.E i).card ≤ 3) → B.Local →
    1-1/(2*(d:ℝ)-centre d p k s + y) ≤ B.optimum}

def best (d p k s : ℕ) [NeZero d] := sSup (corrections d p k s)

theorem sandwich (h : Band d p k s) :
    low d p k s ≤ best d p k s ∧ best d p k s ≤ high d p k s := by
  have hlo : low d p k s ∈ corrections d p k s :=
    ⟨low_pos h,fun _ _ _ => guarantee h⟩
  have hhi : high d p k s ∈ upperBounds (corrections d p k s) := by
    rintro y ⟨hy,he⟩
    obtain ⟨R,inst,B,hn,hc,hw,_,hu⟩ := upper h
    have le := (he R B hn.le hw hc).trans hu
    have pos : 0 < 2*(d:ℝ)-centre d p k s + high d p k s := by
      obtain ⟨S⟩ := has_orbit h
      have lt := sum_le_sum (s:=univ) (fun i _ => S.upper i)
      simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at lt
      have hd : 0 < d := by have := h.large; omega
      linarith only [lt,Nat.cast_pos (α:=ℝ) |>.mpr hd,S.cost_bound]
    by_contra! bad
    have := one_div_lt_one_div_of_lt pos (add_lt_add_right bad _)
    linarith
  exact ⟨le_csSup ⟨_,hhi⟩ hlo,csSup_le ⟨_,hlo⟩ hhi⟩

section
variable {P K : ℕ → ℕ}

omit [NeZero d] in
theorem relative (hp : Tendsto P atTop atTop)
    (hb : ∀ᶠ n in atTop, Band d (P n) (K n) s) :
    Tendsto (fun n => (K n:ℝ)/P n) atTop (𝓝 1) := by
  have hi := ((tendsto_natCast_atTop_atTop (R:=ℝ)).comp hp).const_div_atTop 1
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (g:=fun n => 1-1/(P n:ℝ)) (h:=fun n => 1+1/(P n:ℝ))
    (by simpa using hi.const_sub 1) (by simpa using hi.const_add 1) ?_ ?_
  · filter_upwards [hb] with n h
    have e := h.near
    have pos : 0 < (P n:ℝ) := by exact_mod_cast h.positive
    field_simp
    rcases e with e|e <;> simp [e]; linarith
  filter_upwards [hb] with n h
  have e := h.near
  have pos : 0 < (P n:ℝ) := by exact_mod_cast h.positive
  field_simp
  rcases e with e|e <;> simp [e]; linarith

omit [NeZero d] in
theorem ratios (hp : Tendsto P atTop atTop)
    (hb : ∀ᶠ n in atTop, Band d (P n) (K n) s) :
    (∀ c : ℝ, 0 ≤ c →
      Tendsto (fun n => (2*(P n:ℝ)+1)/(K n+c)) atTop (𝓝 2)) ∧
    Tendsto (fun n => (2*(P n:ℝ)+1)/(P n+K n+1:ℝ)) atTop (𝓝 1) ∧
    Tendsto (fun n => (d:ℝ)/min (P n:ℝ) (K n)) atTop (𝓝 0) := by
  have ht := (tendsto_natCast_atTop_atTop (R:=ℝ)).comp hp
  have inv := ht.const_div_atTop 1
  have rel := relative hp hb
  constructor
  · intro c hc
    have e := (inv.const_add 2).div (rel.add (ht.const_div_atTop c)) (by norm_num)
    norm_num at e
    apply e.congr'
    filter_upwards [hb] with n h
    have hp : 0 < (P n:ℝ) := by exact_mod_cast h.positive
    have hk : 0 < (K n:ℝ) := by exact_mod_cast h.active
    simp only [Pi.div_apply]; field_simp
  constructor
  · have e := (inv.const_add 2).div ((rel.const_add 1).add inv) (by norm_num)
    norm_num at e
    apply e.congr'
    filter_upwards [hb] with n h
    have hp : 0 < (P n:ℝ) := by exact_mod_cast h.positive
    simp only [Pi.div_apply]; field_simp
  have top : Tendsto (fun n => min (P n:ℝ) (K n)) atTop atTop := by
    apply tendsto_atTop.2
    intro b
    filter_upwards [ht.eventually (eventually_ge_atTop (b+1)),hb] with n h e
    simp only [Function.comp_apply] at h
    have hb' : (P n:ℝ) ≤ K n+1 := by
      exact_mod_cast (show P n ≤ K n+1 by have := e.near;omega)
    rw [le_min_iff]
    constructor <;> linarith
  exact top.const_div_atTop d

theorem leading (hp : Tendsto P atTop atTop)
    (hb : ∀ᶠ n in atTop, Band d (P n) (K n) s) :
    Tendsto (fun n => (2*(P n:ℝ)+1)^3 * best d (P n) (K n) s) atTop (𝓝 (s:ℝ)) := by
  obtain ⟨r,t,v⟩ := ratios hp hb
  have lo := ((r ((d:ℝ)^2/2) (by positivity)).sub t).const_mul (s:ℝ)
  have hi := (((r 0 le_rfl).mul (v.const_add 1)).sub t).const_mul (s:ℝ)
  norm_num at lo hi
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' lo hi ?_ ?_
  · filter_upwards [hb] with n h
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left (sandwich h).1
      (show 0 ≤ (2*(P n:ℝ)+1)^3 by positivity))
    have hk : 0 < (K n:ℝ) := by exact_mod_cast h.active
    unfold low scale b
    field_simp
  filter_upwards [hb] with n h
  refine (mul_le_mul_of_nonneg_left (sandwich h).2
    (show 0 ≤ (2*(P n:ℝ)+1)^3 by positivity)).trans_eq ?_
  have hk : 0 < (K n:ℝ) := by exact_mod_cast h.active
  have hm : 0 < min (P n:ℝ) (K n) := zero_lt_one.trans_le (min_bound h)
  unfold high scale b
  field_simp

end

end BlueSkies.CoverageScales.Triples.OddCycle
