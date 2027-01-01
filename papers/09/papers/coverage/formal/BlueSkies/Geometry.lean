module
public import BlueSkies.Words
public import Mathlib.Data.Fin.Tuple.Sort

/-! The passage between the original slack triangle and the word problem.
The triangle law may have an arbitrary finite support, with real weights. -/

@[expose] public section
noncomputable section
namespace BlueSkies.Geometry
open Words Duality Labels

variable {m : ℕ}
abbrev Table (m : ℕ) := Fin m → Vec
abbrev Angle := ↥(simplex Col)

structure Valid (s : Table m) : Prop where
  pos : ∀ j i, 0 < s j i
  sep : ∀ j i k, i ≠ k → 1 ≤ s j i + s j k

def fits (s : Table m) (j : Fin m) (x : Vec) := ∀ i, x i ≤ s j i

open scoped Classical in
def fee (s : Table m) (x : Angle) : Charge m → ℝ :=
  Sum.elim (fun i => if 0 < x.val i then 1 else 0)
    (fun j => if fits s j x.val then 0 else 1)

def Works (s : Table m) (L : ℝ) : Prop :=
  ∃ (I : Type) (_ : Fintype I) (p : I → ℝ), p ∈ simplex I ∧ ∃ f : I → Angle,
     ∀ k, (∑ i, p i * fee s (f i) k) ≤ L * capacity k

theorem rename {s : Table m} {L : ℝ} (σ : Equiv.Perm (Fin m))
    (h : Works (s ∘ σ) L) : Works s L := by
  obtain ⟨I,fi,p,hp,f,hf⟩ := h
  refine ⟨I,fi,p,hp,f,?_⟩
  rintro (k|j)
  · exact hf (.inl k)
  · obtain ⟨u,rfl⟩ := σ.surjective j
    have e (i : I) : fee s (f i) (.inr (σ u)) = fee (s ∘ σ) (f i) (.inr u) := by
      by_cases h : fits s (σ u) (f i).val
      · have h' : fits (s ∘ σ) u (f i).val := h
        simp [fee,h,h']
      · have h' : ¬ fits (s ∘ σ) u (f i).val := h
        simp [fee,h,h']
    simp_rw [e]
    exact hf (.inr u)

structure Codes (s : Table m) (c : Word m) (h : Price m) : Prop where
  pos : ∀ j, 0 < h j
  half : ∀ j, h j ≤ 1/2
  dec : Antitone h
  low : ∀ j, h j ≤ s j (c j)
  high : ∀ j i, i ≠ c j → 1 - h j ≤ s j i

theorem encode {s : Table m} (hs : Valid s) :
    ∃ (σ : Equiv.Perm (Fin m)), ∃ c h, Codes (s ∘ σ) c h := by
  have he : ∀ j, ∃ k, ∀ i, s j k ≤ s j i := by
    intro j
    obtain ⟨k,_,h⟩ := Finset.exists_min_image Finset.univ (s j) Finset.univ_nonempty
    exact ⟨k,fun i => h i (Finset.mem_univ i)⟩
  choose c hc using he
  let h := fun j => min (s j (c j)) (1/2)
  let σ := Tuple.sort (fun j => -h j)
  refine ⟨σ,c ∘ σ,h ∘ σ,?_,?_,?_,?_,?_⟩
  · exact fun j => lt_min (hs.pos _ _) (by norm_num)
  · exact fun j => min_le_right _ _
  · intro j l hjl
    have e : -h (σ j) ≤ -h (σ l) := Tuple.monotone_sort (fun j => -h j) hjl
    exact neg_le_neg_iff.mp e
  · exact fun j => min_le_left _ _
  · intro j i hne
    have h₁ := hs.sep (σ j) i (c (σ j)) hne
    have h₂ := hc (σ j) i
    simp only [Function.comp_apply,h,min_def]
    split <;> linarith

def edge (k l : Col) (t : ℝ) : Vec :=
  fun i => if k = i then 0 else if l = i then t else 1-t

theorem edge_mem {k l : Col} (d : k ≠ l) {t : ℝ} (ht : 0 ≤ t) (hu : t ≤ 1) :
    edge k l t ∈ simplex Col := by
  constructor
  · intro i
    simp only [edge]
    split_ifs <;> linarith
  · rw [Fin.sum_univ_three]
    fin_cases k <;> fin_cases l <;> simp [edge] at d ⊢

theorem edge_le {k l : Col} {t : ℝ} (ht : t ≤ 1/2) (i : Col) :
    edge k l t i ≤ 1-t := by
  simp only [edge]
  split_ifs <;> linarith

theorem zero_fee {s : Table m} {j : Fin m} {x : Angle} (h : fits s j x.val) :
    fee s x (.inr j) = 0 := by simp [fee,h]

theorem one_fee (s : Table m) (x : Angle) (k : Charge m) : fee s x k ≤ 1 := by
  cases k <;> simp only [fee,Sum.elim_inl,Sum.elim_inr] <;> split <;> norm_num

theorem edge_axis (s : Table m) {x : Angle} {k : Col} (hx : x.val k = 0) (i : Col) :
    fee s x (.inl i) ≤ 1 - if k = i then 1 else 0 := by
  by_cases e : k = i
  · subst i
    simp [fee,hx]
  · simpa [e] using one_fee s x (.inl i)

theorem realize_mid {s : Table m} {c : Word m} {h : Price m} (hs : Codes s c h) (k : Col) :
    ∃ x : Angle, ∀ i, fee s x i ≤ cost c (.inr (.inl k)) i := by
  obtain ⟨l,hl⟩ := exists_ne k
  let x : Angle := ⟨edge k l (1/2),edge_mem hl.symm (by norm_num) (by norm_num)⟩
  refine ⟨x,?_⟩
  rintro (i|j)
  · exact edge_axis s (x:=x) (k:=k) (by simp [x,edge]) i
  · by_cases e : c j = k
    · have hf : fits s j x.val := by
        intro i
        by_cases d : i = k
        · subst i
          simp [x,edge]
          exact (hs.pos j).le.trans ((hs.low j).trans_eq (by rw [e]))
        · exact (edge_le (k:=k) (l:=l) le_rfl i).trans
            ((sub_le_sub le_rfl (hs.half j)).trans (hs.high j i (by rwa [e])))
      rw [zero_fee hf]
      simp [cost,miss,e]
    · simpa [cost,miss,e] using one_fee s x (.inr j)

theorem realize_pivot {s : Table m} {c : Word m} {h : Price m}
    (hs : Codes s c h) (j : Fin m) (k : Col) :
    ∃ x : Angle, ∀ i, fee s x i ≤ cost c (.inr (.inr (j,k))) i := by
  by_cases hk : k = c j
  · obtain ⟨x,hx⟩ := realize_mid hs k
    refine ⟨x,fun i => ?_⟩
    have e : cost c (.inr (.inr (j,k))) i = cost c (.inr (.inl k)) i := by
      cases i <;> simp [cost,axis,miss,hk]
    rw [e]
    exact hx i
  let x : Angle := ⟨edge k (c j) (h j),edge_mem hk (hs.pos j).le (by linarith [hs.half j])⟩
  have xk : x.val k = 0 := by simp [x,edge]
  refine ⟨x,?_⟩
  rintro (i|l)
  · exact edge_axis s xk i
  · by_cases e : j = l
    · subst l
      have hf : fits s j x.val := by
        intro i
        by_cases d : i = c j
        · subst i; simpa [x,edge,hk] using hs.low j
        · exact (edge_le (hs.half j) i).trans (hs.high j i d)
      rw [zero_fee hf]
      simp [cost,miss,hk]
    by_cases f : j.val+1 ≤ l.val ∧ c l = k
    · have hf : fits s l x.val := by
        intro i
        by_cases d : i = k
        · subst i; rw [xk]
          exact (hs.pos l).le.trans ((hs.low l).trans_eq (by rw [f.2]))
        · exact (edge_le (hs.half j) i).trans
            ((sub_le_sub le_rfl (hs.dec (show j ≤ l by omega))).trans
              (hs.high l i (by rwa [f.2])))
      rw [zero_fee hf]
      simp [cost,miss,hk,e,f]
    · simpa only [cost,Sum.elim_inr,miss,ite_eq_right hk,ite_eq_right e,ite_eq_right f,sub_zero] using one_fee s x (.inr l)

theorem realize {s : Table m} {c : Word m} {h : Price m}
    (hs : Codes s c h) (r : Move m) :
    ∃ x : Angle, ∀ i, fee s x i ≤ cost c r i := by
  rcases r with k|k|⟨j,k⟩
  · let x : Angle := ⟨_,point_mem k⟩
    refine ⟨x,?_⟩
    rintro (i|j)
    · by_cases e : k = i <;> simp [fee,x,cost,axis,e]
    · exact one_fee s x (.inr j)
  · exact realize_mid hs k
  · exact realize_pivot hs j k

theorem lower {s : Table m} (hs : Valid s) {L : ℝ}
    (h : ∀ c : Word m, Feasible (cost c) capacity L) : Works s L := by
  obtain ⟨σ,c,t,code⟩ := encode hs
  obtain ⟨p,hp,hc⟩ := h c
  choose f hf using realize code
  apply rename σ
  refine ⟨Move m,inferInstance,p,hp,f,fun k => ?_⟩
  exact (Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hf i k) (hp.1 i)).trans (hc k)

/-- The sharp tables. Row zero has the *largest* scale. -/
def scaleAt (j : Fin m) : ℝ := (1/8 : ℝ) ^ (j.val+1)
def hard (c : Word m) : Table m :=
  fun j i => if c j = i then scaleAt j else 1 - scaleAt j / 2

theorem positive (j : Fin m) : 0 < scaleAt j := pow_pos (by norm_num) _
theorem small (j : Fin m) : scaleAt j ≤ 1/8 := by
  have h := pow_le_pow_of_le_one (by norm_num : (0:ℝ) ≤ 1/8) (by norm_num)
    (by omega : 1 ≤ j.val+1)
  simpa [scaleAt] using h

theorem separate {j l : Fin m} (hj : j < l) : 8 * scaleAt l ≤ scaleAt j := by
  have h := pow_le_pow_of_le_one (by norm_num : (0:ℝ) ≤ 1/8) (by norm_num)
    (by omega : j.val+1+1 ≤ l.val+1)
  rw [pow_succ _ (j.val+1)] at h
  unfold scaleAt
  linarith

theorem valid_hard (c : Word m) : Valid (hard c) := by
  constructor
  · intro j i
    unfold hard; split <;> linarith [small j,positive j]
  · intro j i k h
    have ht := small j
    have hp := positive j
    unfold hard
    grind

theorem hard_sum (c : Word m) (j : Fin m) : (∑ i, hard c j i) = 2 := by
  rw [Fin.sum_univ_three]
  unfold hard
  generalize c j = k
  fin_cases k <;> simp <;> ring

theorem hard_lt (c : Word m) (j : Fin m) (i : Col) : hard c j i < 1 := by
  unfold hard
  split <;> linarith [small j,positive j]

structure Rank (x : Angle) (i b a : Col) : Prop where
  diff : Distinct i b a
  lo : x.val i ≤ x.val b
  hi : x.val b ≤ x.val a
  sum : x.val i + x.val b + x.val a = 1

theorem rank (x : Angle) : ∃ i b a, Rank x i b a := by
  obtain ⟨t,r,h⟩ := sorted _ x.property.1
  have e : Growth.total t = 1 := (rep_total r).symm.trans x.property.2
  obtain ⟨i,b,a,d,xi,xb,xa⟩ := r
  exact ⟨i,b,a,d,by rw [xi,xb]; exact h.2.1,by rw [xb,xa]; exact h.2.2,
    by rw [xi,xb,xa]; exact e⟩

variable {x : Angle} {i b a : Col} {c : Word m}

theorem scale_fit (r : Rank x i b a) {j : Fin m} (h : fits (hard c) j x.val) :
    scaleAt j ≤ 4*x.val b ∧ (i ≠ c j → x.val b ≤ scaleAt j) := by
  have hp : 1/3 ≤ x.val a := by linarith [r.sum,r.lo,r.hi]
  have ne : c j ≠ a := by
    intro e
    have hx := h a
    simp [hard,e] at hx
    linarith [small j]
  have hu := h a
  simp [hard,ne] at hu
  refine ⟨by linarith [r.sum,r.lo],?_⟩
  intro hi
  have hj := h (c j)
  simp [hard] at hj
  rcases exhaust r.diff (c j) with e|e|e
  · exact (hi e.symm).elim
  · rwa [e] at hj
  · exact (ne e).elim

/-- Every fitting row except a possible pivot has the omitted colour
and comes strictly later in counter time. -/
theorem dominate (r : Rank x i b a) {j : Fin m} (h : fits (hard c) j x.val)
    (hj : i ≠ c j) {l : Fin m} (f : fits (hard c) l x.val) (hn : j ≠ l) :
    j.val+1 ≤ l.val ∧ c l = i := by
  obtain ⟨hu,hb⟩ := scale_fit r h
  obtain ⟨hv,ha⟩ := scale_fit r f
  have hlo := hb hj
  have e : j < l := by
    rcases lt_or_gt_of_ne hn with h|h
    · exact h
    · linarith [positive j,separate h]
  refine ⟨e,?_⟩
  by_contra h
  linarith [ha (Ne.symm h),separate e,positive l]

theorem edge_pay (r : Rank x i b a) (hb : 0 < x.val b) (k : Col) :
    (1 - if i = k then 1 else 0 : ℝ) ≤ (if 0 < x.val k then 1 else 0 : ℝ) := by
  rcases exhaust r.diff k with e|e|e
  · subst k; simp; split <;> norm_num
  · subst k; simp [r.diff.1,hb]
  · subst k; simp [r.diff.2.1,hb.trans_le r.hi]

theorem pay_vertex (r : Rank x i b a) (hb : ¬0 < x.val b) (c : Word m) :
    ∀ k, cost c (.inl a) k ≤ fee (hard c) x k := by
  have ee : x.val a = 1 := by linarith [r.sum,r.lo,x.property.1 i]
  rintro (k|j)
  · simp only [cost,axis,fee,Sum.elim_inl]
    split_ifs with h t
    all_goals norm_num
    subst k; linarith
  · have hn : ¬fits (hard c) j x.val := fun f => by
      linarith [f a,hard_lt c j a]
    simp [cost,miss,fee,hn]

theorem replace_point (c : Word m) (x : Angle) :
    ∃ r : Move m, ∀ k, cost c r k ≤ fee (hard c) x k := by
  obtain ⟨i,b,a,r⟩ := rank x
  by_cases hb : 0 < x.val b
  case neg => exact ⟨_,pay_vertex r hb c⟩
  by_cases hj : ∃ j, fits (hard c) j x.val ∧ i ≠ c j
  · obtain ⟨j,hf,hj⟩ := hj
    refine ⟨.inr (.inr (j,i)),?_⟩
    rintro (k|l)
    · exact edge_pay r hb k
    · by_cases f : fits (hard c) l x.val
      · rw [zero_fee f]
        by_cases hn : j = l
        · subst l; simp [cost,miss,hj]
        · have e := dominate r hf hj f hn
          simp only [cost,Sum.elim_inr,miss,ite_eq_right hj,ite_eq_right hn,
                     ite_eq_left e,sub_zero,sub_self,le_refl]
      · simp only [cost,miss,ite_eq_right hj,Sum.elim_inr,fee,ite_eq_right f]
        split_ifs <;> norm_num
  · refine ⟨.inr (.inl i),?_⟩
    rintro (k|l)
    · exact edge_pay r hb k
    · by_cases f : fits (hard c) l x.val
      · have e : c l = i := by by_contra h; exact hj ⟨l,f,Ne.symm h⟩
        simp [cost,miss,fee,f,e]
      · simp only [cost,miss,Sum.elim_inr,fee,ite_eq_right f]
        split <;> norm_num

/-- Push the weight of each atom to its dominating move. No mesh or
bounded denominator restriction on the triangle coordinates is needed. -/
theorem upper {L : ℝ} (h : Works (hard c) L) : Feasible (cost c) capacity L := by
  obtain ⟨I,fi,p,⟨hp,he⟩,f,hf⟩ := h
  choose r hr using fun i => replace_point c (f i)
  let q (u : Move m) := ∑ i, if r i = u then p i else 0
  refine ⟨q,⟨fun u => Finset.sum_nonneg (fun i _ => ?_),?_⟩,?_⟩
  · split; exact hp i; exact le_rfl
  · unfold q
    rw [Finset.sum_comm]
    simpa using he
  · intro k
    simp only [q, Finset.sum_mul, ite_mul, zero_mul]
    rw [Finset.sum_comm]
    simpa using (Finset.sum_le_sum (s := Finset.univ) (fun i _ =>
      mul_le_mul_of_nonneg_left (hr i k) (hp i))).trans (hf k)

/-- The optimal coverage over all finite-support laws on the continuous
simplex, for each admissible row count, equals the word-game value. -/
def guaranteed (m : ℕ) : Set ℝ :=
  {q | ∀ s : Table m, Valid s → Works s (1-q)}

theorem reduce (m : ℕ) : guaranteed m = attainable m := by
  ext q
  exact ⟨fun h c => upper (h (hard c) (valid_hard c)),fun h _ hs => lower hs h⟩

theorem sharp (n : ℕ) :
    IsGreatest (guaranteed (n+4))
      ((11*(Growth.pad n).x - 4)/(15*(Growth.pad n).x - 6)) := by
  rw [reduce]
  exact padovan n

end BlueSkies.Geometry
