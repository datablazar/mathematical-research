module
public import BlueSkies.CoverageNextReduction

/-! Widely separated scales realise every ordered list. Nominal edge
weights need not be attained, even if the pattern lacks a full set of anchors. -/
@[expose] public section
noncomputable section
namespace BlueSkies.CoverageScales.Pattern
open Finset Duality Laws
open scoped Classical

variable {R : Type} {d : ℕ} [NeZero d] {B : Table R d}

/-- A family of common, prescribed deletion witnesses. -/
def Cuts (B : Table R d) :=
  ∀ k y, Delete k y → ∃ z : R → ℝ, ∀ r i, i ∈ B.E r → i ≠ k → B.inside r i (z r) y

/-- The nominal bounds suffice since every cut has a common witness. -/
theorem support_base (hd : 3 ≤ d) (hc : Cuts B) (s : R → Fin d → ℝ)
    (hw : ∀ r i, Both B.E r i → B.weight r i = base d - s r i) :
    Supports B s := by
  intro A hA x hx h
  obtain ⟨y,hy⟩ := integrate hd (v:=fun i => base d - x i) (by
    rw [sum_sub_distrib,base_sum,hx.2,sub_self])
  have e (r : R) : ∃ z, ∀ i, i ∈ A r → B.inside r i z y := by
    apply B.intersect
    intro i hi j hj
    by_cases he : j = i+1
    · subst j
      have f := hw r i ⟨hA r hi,hA r hj⟩
      have g := hy i
      unfold Table.weight at f
      unfold diff at g
      linarith [h r i ⟨hi,hj⟩]
    obtain ⟨Y,hY⟩ := deletion hd (i+1)
    obtain ⟨z,hz⟩ := hc (i+1) Y hY
    have hm (k : Fin d) (_ : k ≠ i) (hne : k ≠ i+1) :
        Y k - y k ≤ Y (k+1) - y (k+1) := by
      have f := hY k
      have g := hy k
      simp only [diff,vertex,ite_eq_right (Ne.symm hne),sub_zero] at f g
      linarith [hx.1 k]
    have e := cut_max (fun k => Y k - y k) i hm j he
    linarith [(hz r i (hA r hi) (succ_ne hd i).symm).1, (hz r j (hA r hj) he).2]
  choose z hz using e
  exact ⟨z,y,hz⟩

variable [Fintype R] (W : Word R d) {h : Fin (Fintype.card R) → ℝ}

/-- A retained edge constrains a single nominal deficit. -/
theorem before (hd : 3 ≤ d) (hs : Separated d h) {x : Fin d → ℝ}
    {A : Mask R d} (kept : ∀ r i, Both A r i →
      x i ≤ hard (h (W.rank r)) (W.mark r) i)
    {r j : R} {i : Fin d} (hi : W.low A r i) (hlt : W.rank r < W.rank j) :
    x i < h (W.rank j) / ((d:ℝ)-1)^2 := by
  have hd' : (3:ℝ) ≤ d := by exact_mod_cast hd
  have lt := (lt_div_iff₀ (show 0 < ((d:ℝ)-1)^2 by exact pow_pos (by linarith) _)).mpr
    ((mul_comm _ _).trans_lt (hs.gap (W.rank r) (W.rank j) hlt))
  exact lt_of_le_of_lt (by simpa [hard,hi.1] using kept r i hi.2) lt

theorem separates (hd : 3 ≤ d) (hs : Separated d h)
    (A : Mask R d) (x : Fin d → ℝ) (sumx : (∑ i, x i) = 1)
    (kept : ∀ r i, Both A r i → x i ≤ hard (h (W.rank r)) (W.mark r) i) :
    W.safe A := by
  apply W.plays
  have hd' : (3:ℝ) ≤ d := by exact_mod_cast hd
  have hd0 : 0 < (d:ℝ) := by linarith
  have h1 : 0 < (d:ℝ)-1 := by linarith
  rintro (e|⟨j,k,hk,g⟩)
  · have f (i : Fin d) (_ : i ∈ univ) : x i < base d := by
      obtain ⟨r,hr⟩ := e i
      have le : x i ≤ h (W.rank r) := by simpa [hard,hr.1] using kept r i hr.2
      exact le.trans_lt ((lt_div_iff₀ hd0).mpr (hs.tiny _))
    exact (sum_lt_sum_of_nonempty univ_nonempty f).not_ge ((base_sum d).trans sumx.symm).le
  · let S := univ.erase k
    have card : S.card = d-1 := by simp [S]
    have pos : S.Nonempty := card_pos.mp (by omega)
    have f (i : Fin d) (hi : i ∈ S) :
        x i < h (W.rank j) / ((d:ℝ)-1)^2 := by
      obtain ⟨r,hr,lt⟩ := g i (mem_erase.mp hi).1
      exact before W hd hs kept hr lt
    have lt := sum_lt_sum_of_nonempty pos f
    rw [sum_const,card,nsmul_eq_mul,Nat.cast_sub (show 1 ≤ d by omega),Nat.cast_one] at lt
    have alg : ((d:ℝ)-1) * (h (W.rank j) / ((d:ℝ)-1)^2) = h (W.rank j)/((d:ℝ)-1) := by
      field_simp
    rw [alg] at lt
    have le := (kept j k hk).trans
      (hard_bounds hd (hs.pos _) (hs.half _) (W.mark j) k).2
    rw [←add_sum_erase _ _ (mem_univ k)] at sumx
    unfold S at lt
    linarith

/-- A table for the chosen word, with exactly the requested observed
cells and a strict inequality between the endpoints of every interval. -/
theorem realise (hd : 3 ≤ d) (E : Mask R d) :
    ∃ B : Table R d, B.E = E ∧ B.Local ∧ (∀ r i, B.l r i < B.u r i) ∧
      ∀ A : Mask R d, A ≤ E → (Fits B A ↔ W.safe A) := by
  obtain ⟨h,hs⟩ := separated_exists hd (Fintype.card R)
  let t (r : R) := h (W.rank r)
  let s (r : R) := hard (t r) (W.mark r)
  have build (r : R) : ∃ p, Realizes univ (s r) p := by
    refine realize_slacks hd univ _ ?_ (jump_sum hd _ _) ?_
    · intro i
      have a := (base_estimates hd (hs.pos (W.rank r)) (hs.half _)).1
      exact (hard_bounds hd (hs.pos (W.rank r)) (hs.half _) (W.mark r) i).2.trans
        (sub_le_self _ a.le)
    · intro i
      exact hard_sep hd (hs.pos _) (hs.half _) _ _ _ (succ_ne hd i).symm
  choose p hp using build
  have hpos (r : R) (i : Fin d) := (hp r).positive i
    (in_boundary (mem_univ i)).1
  let B : Table R d := ⟨E,fun r => (p r).l,fun r => (p r).u,fun r i _ => (hpos r i).le⟩
  have hk : Cuts B := by
    intro k y hy
    choose z hz using fun r => (hp r).fit k y hy
    exact ⟨z,fun r i _ e => hz r i (in_boundary (mem_univ i)).1 e⟩
  have localB : B.Local := by
    intro k
    obtain ⟨y,hy⟩ := deletion hd k
    obtain ⟨z,hz⟩ := hk k y hy
    exact ⟨z,y,hz⟩
  have hw (r : R) (i : Fin d) : B.weight r i = base d - s r i :=
    (hp r).weight i (mem_univ i)
  have ho : Ordered B W s t := by
    refine ⟨fun r => (hs.pos _).le,fun r => hs.half _,fun r j h => hs.sorted.monotone h,
      fun r i _ => (hard_bounds hd (hs.pos _) (hs.half _) _ _).1,?_⟩
    intro r i _ ne
    simp only [s,hard,ite_eq_right ne]
    exact sub_le_sub_left (base_estimates hd (hs.pos _) (hs.half _)).2.1.le _
  refine ⟨B,rfl,localB,hpos,fun A hA => ⟨?_,dominate (support_base hd hk s
    (fun r i _ => hw r i)) ho hA⟩⟩
  rintro ⟨z,y,hf⟩
  refine separates W hd hs A (fun i => base d - diff y i) ?_ ?_
  · rw [sum_sub_distrib,base_sum,sum_diff,sub_zero]
  intro r i e
  have le := Table.weight_le (hf r i e.1) (hf r (i+1) e.2)
  rw [hw] at le
  change base d - diff y i ≤ s r i
  linarith

end BlueSkies.CoverageScales.Pattern
