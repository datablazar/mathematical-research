module
public import BlueSkies.CoverageScalesLaw

/-! Simultaneous control of all incident-cell subsets, including the
complete cycle and rows with one or more absent edges. -/
@[expose] public section
noncomputable section
namespace BlueSkies.CoverageScales
open Finset Duality Laws
open scoped Classical

variable {d w a M : ℕ} [NeZero d]
variable {A J : Finset (Fin d)} {s : Fin d → ℝ} {h : Fin M → ℝ}

theorem boundary_mono (hA : A ⊆ J) : boundary A ⊆ boundary J :=
  union_subset_union hA (image_mono _ hA)

theorem simple_row (r : Row w h J s) (hA : A ⊆ J) (small : A.card ≤ 1 ∨ ∃ k ∈ J, s k = 0)
    (hne : A.Nonempty) :
    ∃ c, ∀ x ∈ simplex (Fin d), Hit A s x → 0 < x c := by
  rcases small with hs|⟨k,hk,ek⟩
  · obtain ⟨k,hk⟩ := hne
    refine ⟨k,fun x _ hit => ?_⟩
    obtain ⟨i,hi,vi⟩ := hit
    rw [card_le_one.mp hs _ hk _ hi]
    exact (r.nn _ (hA hi)).trans_lt vi
  · refine ⟨k,fun x hx hit => ?_⟩
    obtain ⟨i,hi,vi⟩ := hit
    by_cases eq : i=k
    · rw [←eq]
      exact (r.nn _ (hA hi)).trans_lt vi
    have hx1 : x i ≤ 1 :=
      (single_le_sum (f:=x) (fun j _ => hx.1 j) (mem_univ i)).trans_eq hx.2
    linarith [r.sep i (hA hi) k hk eq]

theorem exceptional (r : Row w h J s) (hJ : 2 ≤ J.card) (hpos : ∀ i ∈ J, 0 < s i) :
    ∃ l c, (∀ i ∈ J, h l ≤ s i) ∧ ∀ i ∈ J, i ≠ c → 1-h l ≤ s i := by
  obtain ⟨l,lo,he⟩ := r.level hJ hpos
  rcases he with he|⟨c,hc,he⟩
  · exact ⟨l,0,lo,fun i hi _ => by linarith [lo i hi]⟩
  · exact ⟨l,c,lo,fun i hi ne => by linarith [r.sep i hi c hc ne]⟩

/-- The three cases on the chosen scale. A strict violation is
impossible at equality with the threshold. -/
theorem split_hits (sd : 3 ≤ d) (t : Scales h) (l : Fin M) (c : Fin d)
    (lo : ∀ i ∈ A, h l ≤ s i) (hi : ∀ i ∈ A, i ≠ c → 1-h l ≤ s i)
    (j : Fin M) (i : Fin d) (hit : Hit A s (splitPoint (h j) i)) :
    (j < l → i+1 ∈ A) ∧ (j = l → c = i+1) ∧ (l < j → c = i ∨ c = i+1) := by
  obtain ⟨k,hk,vi⟩ := hit
  have e := lo k hk
  rcases split_cases sd (h j) i k with ⟨rfl,eq⟩|⟨rfl,eq⟩|eq
  · have hjl : l < j := t.sorted.lt_iff_lt.mp (by linarith)
    refine ⟨fun hh => (hh.asymm hjl).elim, fun hh => (hjl.ne' hh).elim,fun _ => .inl ?_⟩
    by_contra hn
    linarith [hi _ hk (Ne.symm hn), t.half l,t.half j]
  · refine ⟨fun _ => hk,?_⟩
    have same (hjl : l ≤ j) : c = i+1 := by
      by_contra hn
      linarith [hi _ hk (Ne.symm hn),t.sorted.monotone hjl]
    exact ⟨fun he => same he.ge,fun he => .inr (same he.le)⟩
  · linarith [t.pos l]

theorem split_average (sz : Size d w a) (t : Scales h) (l : Fin M) (c : Fin d)
    (lo : ∀ i ∈ A, h l ≤ s i) (hi : ∀ i ∈ A, i ≠ c → 1-h l ≤ s i)
    (hk : A.card ≤ a) :
    (∑ j, W a j * ∑ i, bit (Hit A s (splitPoint (h j) i))) ≤ 2*Z a M - 1 := by
  have causes := split_hits sz.dim t l c lo hi
  refine forward_bound sz.lower l _ ?_ ?_ ?_
  · intro j hj
    apply le_trans _ (Nat.cast_le.mpr hk)
    exact count_bound A _ (Equiv.addRight 1) (fun i hit => (causes j i hit).1 hj)
  · refine (count_bound {c} _ (Equiv.addRight 1) ?_).trans (by simp)
    intro i hit
    exact mem_singleton.mpr ((causes l i hit).2.1 rfl).symm
  · intro j hj
    exact count_pair c _ (fun i hit => (causes j i hit).2.2 hj)

/-- Raw Hall capacity, before dividing by the common total mass.
For a proper-width table the spare capacity is exactly a-k when
the k edges touch k+1 vertices. -/
theorem budget (sz : Size d w a) (M : ℕ) (hk : 2 ≤ A.card)
    (hwidth : (boundary A).card ≤ w) :
    U w a M * A.card + V w a * (2 * Z a M - 1) ≤ T a M * (boundary A).card := by
  have hne : A.Nonempty := card_pos.mp (by omega)
  have ka : (A.card:ℝ) ≤ a := by exact_mod_cast edge_count sz hne hwidth
  have k2 : (2:ℝ) ≤ A.card := by exact_mod_cast hk
  have zn := Z_nonneg (M:=M) sz.lower
  by_cases hall : A = univ
  · rw [hall,boundary_all,card_univ,Fintype.card_fin] at hwidth ⊢
    rcases sz.shape with hw|⟨hw,ha⟩
    · omega
    rw [hw,←ha]
    unfold U V T H
    exact le_of_eq (by ring)
  have card : (A.card:ℝ) + 1 ≤ (boundary A).card := by exact_mod_cast boundary_growth hne hall
  apply le_trans _ (mul_le_mul_of_nonneg_left card (T_pos sz.lower).le)
  rcases sz.shape with ⟨hw,_⟩|⟨hw,_⟩
  · rw [hw]
    unfold U V T H
    rw [Nat.cast_add,Nat.cast_one]
    linarith only [ka]
  · rw [hw]
    unfold U V T H
    linarith only [ka,zn,mul_le_mul_of_nonneg_right k2 zn]

/-- The same law works for every admissible row and every Hall subset. -/
theorem all_tests (sz : Size d w a) (t : Scales h) (r : Row w h J s) :
    Hall (mixture sz M) (draw h) J s (rate d w a M) := by
  intro A hA
  have rp : 0 < rate d w a M := div_pos (T_pos sz.lower) (D_pos sz M)
  by_cases hne : A.Nonempty
  case neg =>
    have he (x : Fin d → ℝ) : ¬ Hit A s x := fun ⟨i,hi,_⟩ => hne ⟨i,hi⟩
    simpa [prob,he] using mul_nonneg rp.le (Nat.cast_nonneg (α:=ℝ) (boundary A).card)
  by_cases trivialRow : A.card ≤ 1 ∨ ∃ k ∈ J, s k = 0
  · obtain ⟨c,hc⟩ := simple_row r hA trivialRow hne
    have hcap : (2:ℝ) ≤ (boundary A).card := by exact_mod_cast boundary_two sz.dim hne
    refine le_trans ?_ ((axis sz h c).trans (mul_le_mul_of_nonneg_left hcap rp.le))
    exact Laws.mono _ fun z hz => hc _ (draw_mem t z) hz
  have hcard : 2 ≤ A.card := by
    have hn := not_or.mp trivialRow
    omega
  have hpos (i) (hi : i ∈ J) : 0 < s i :=
    lt_of_le_of_ne (r.nn i hi) (fun he => trivialRow (.inr ⟨i,hi,he.symm⟩))
  obtain ⟨l,c,lo,hi⟩ := exceptional r (hcard.trans (card_le_card hA)) hpos
  have bw := (card_le_card (boundary_mono hA)).trans r.width
  refine mixture_bound sz _ ?_ ?_ (budget sz M hcard bw)
  · exact count_bound A _ (Equiv.refl _)
      (fun _ hit => vertex_hits (fun _ hx => r.nn _ (hA hx)) hit)
  · exact split_average sz t l c (A:=A) (s:=s)
      (fun _ hx => lo _ (hA hx)) (fun _ hx => hi _ (hA hx)) (edge_count sz hne bw)

end BlueSkies.CoverageScales
