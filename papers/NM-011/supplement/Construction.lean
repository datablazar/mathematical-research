import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Ring

/-! Explicit division on the open unit cube. Lean's quotient by zero is zero.
The formulas below therefore specify values on all coordinate planes. -/
noncomputable section
namespace Division

def radius (q x y : ℝ) := max (|x|^q) |y|
def ratio (q x y : ℝ) := y / radius q x y
def keep (q x y : ℝ) := 1 - ratio q x y ^ 2
def coeff (q x y : ℝ) := x * ratio q x y / radius q x y
def rest (q y z : ℝ) := y*z*keep q y z
def first (q x y z : ℝ) := coeff q x y * keep q y z
def middle (q x y z : ℝ) := keep q x y * rest q y z / x
def last (q _x y z : ℝ) := coeff q y z

structure Range (q : ℝ) : Prop where
  pos : 0 < q
  lt : q < 1
  bal : 2 ≤ q*q+2*q

variable {q x y z u v w H δ : ℝ}

private theorem split_pow (hq : Range q) (hx : 0 ≤ x) : x^q*x^(1-q) = x := by
  rw [← Real.rpow_add_of_nonneg hx hq.pos.le (sub_nonneg.mpr hq.lt.le),
    add_sub_cancel, Real.rpow_one]

private theorem rad (q x y : ℝ) : 0 ≤ radius q x y :=
  (abs_nonneg _).trans (le_max_right _ _)

private theorem mul_ratio (q x y : ℝ) : radius q x y * ratio q x y = y := by
  unfold ratio
  by_cases h : radius q x y = 0
  · have hy : |y| ≤ 0 := (le_max_right _ _).trans (le_of_eq h)
    rw [h,zero_mul,(abs_nonpos_iff.mp hy)]
  exact mul_div_cancel₀ _ h

private theorem ratio_le (q x y : ℝ) : |ratio q x y| ≤ 1 := by
  unfold ratio
  rcases (rad q x y).eq_or_lt with e | e
  · simp [← e]
  rw [abs_div, abs_of_pos e, div_le_iff₀ e, one_mul]
  exact le_max_right _ _

private theorem keep_le (q x y : ℝ) : |keep q x y| ≤ 1 := by
  have e := pow_le_pow_left₀ (abs_nonneg _) (ratio_le q x y) 2
  rw [sq_abs,one_pow] at e
  unfold keep
  rw [abs_of_nonneg (sub_nonneg.mpr e)]
  exact sub_le_self _ (sq_nonneg _)

private theorem support (h : keep q x y ≠ 0) : |y| ≤ |x|^q := by
  by_contra! hy
  have hn : |y| ≠ 0 := ne_of_gt ((Real.rpow_nonneg (abs_nonneg x) q).trans_lt hy)
  apply h
  unfold keep ratio radius
  rw [max_eq_right hy.le, div_pow, sq_abs, div_self (pow_ne_zero 2 (abs_ne_zero.mp hn)), sub_self]

private theorem mul_coeff (q x y : ℝ) :
    radius q x y * coeff q x y = x * ratio q x y := by
  unfold coeff
  by_cases h : radius q x y = 0
  · simp [ratio,h]
  exact mul_div_cancel₀ _ h

private theorem middle_mul (hq : Range q) (x y z : ℝ) :
    x * middle q x y z = keep q x y * rest q y z := by
  by_cases e : x = 0
  · subst x
    by_cases h : keep q 0 y = 0
    · simp [h]
    have hy := support h
    rw [abs_zero,Real.zero_rpow hq.pos.ne',abs_nonpos_iff] at hy
    simp [rest,hy]
  exact mul_div_cancel₀ _ e

theorem identity (hq : Range q) (x y z : ℝ) :
    x*y*z = y^2*z*first q x y z + x^2*middle q x y z + x*z^2*last q x y z := by
  have step (s t : ℝ) : t * coeff q s t = s*(1-keep q s t) := by
    calc
      _ = ratio q s t * (radius q s t * coeff q s t) := by
        rw [← mul_assoc, mul_comm (ratio _ _ _),mul_ratio]
      _ = _ := by rw [mul_coeff]; unfold keep; ring
  unfold first last
  rw [show y^2*z*(coeff q x y*keep q y z) = y*z*(y*coeff q x y)*keep q y z by ring,
    show x^2*middle q x y z = x*(x*middle q x y z) by ring,
    show x*z^2*coeff q y z = x*z*(z*coeff q y z) by ring,
    step, step, middle_mul hq]
  unfold rest
  ring

private theorem coeff_le (hq : Range q) (x y : ℝ) : |coeff q x y| ≤ |x|^(1-q) := by
  rcases (rad q x y).eq_or_lt with e | e
  · simpa [coeff, ← e] using Real.rpow_nonneg (abs_nonneg x) (1-q)
  apply le_of_mul_le_mul_left _ e
  calc
    _ = |x| * |ratio q x y| := by
      rw [← abs_of_pos e, ← abs_mul, mul_coeff,abs_mul]
    _ ≤ |x| := mul_le_of_le_one_right (abs_nonneg _) (ratio_le _ _ _)
    _ = |x|^q * |x|^(1-q) := (split_pow hq (abs_nonneg x)).symm
    _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)

private theorem prod_diff (a b c d : ℝ) :
    |a*b-c*d| ≤ |a| * |b-d| + |a-c| * |d| := by
  rw [← abs_mul, ← abs_mul]
  exact (by rw [show a*b-c*d = a*(b-d)+(a-c)*d by ring]; exact abs_add_le _ _)

private theorem divide_diff {a b c d m : ℝ} (hb : |b| ≤ m) (hd : |d| ≤ m) :
    max |a| |c| * |b-d| ≤ |a*b-c*d| + |a-c| * m := by
  have aux (s t r p : ℝ) (hp : |p| ≤ m) :
      |s| * |t-p| ≤ |s*t-r*p| + |s-r| * m := by
    rw [← abs_mul,show s*(t-p)=s*t-r*p + (r-s)*p by ring]
    refine (abs_add_le _ _).trans (add_le_add le_rfl ?_)
    rw [abs_mul,abs_sub_comm r s]
    exact mul_le_mul_of_nonneg_left hp (abs_nonneg _)
  rcases le_total |a| |c| with e|e
  · rw [max_eq_right e, abs_sub_comm b, abs_sub_comm (a*b), abs_sub_comm a]
    exact aux _ _ _ _ hb
  rw [max_eq_left e]
  exact aux _ _ _ _ hd

private theorem power_gap (hq : Range q) (x u : ℝ) :
    abs (|x|^q - |u|^q) * (max |x| |u|)^(1-q) ≤ |x-u| := by
  have aux (a b : ℝ) (hb : 0 ≤ b) (hab : b ≤ a) :
      |a^q-b^q| * a^(1-q) ≤ |a-b| := by
    rw [abs_of_nonneg (sub_nonneg.mpr (Real.rpow_le_rpow hb hab hq.pos.le)),
      abs_of_nonneg (sub_nonneg.mpr hab),sub_mul,split_pow hq (hb.trans hab)]
    exact sub_le_sub_left ((split_pow hq hb).symm.le.trans
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hb hab (sub_nonneg.mpr hq.lt.le))
        (Real.rpow_nonneg hb _))) _
  refine le_trans ?_ (abs_abs_sub_abs_le x u)
  rcases le_total |u| |x| with e|e
  · rw [max_eq_left e]; exact aux _ _ (abs_nonneg _) e
  rw [max_eq_right e, abs_sub_comm (|x|^q), abs_sub_comm |x|]
  exact aux _ _ (abs_nonneg _) e


private theorem radius_gap (hq : Range q) (bound : max |x| |u| ≤ 1)
    (dx : |x-u| ≤ δ) (dy : |y-v| ≤ δ) :
    |radius q x y - radius q u v| * (max |x| |u|)^(1-q) ≤ δ := by
  have hn : 0 ≤ max |x| |u| := (abs_nonneg x).trans (le_max_left _ _)
  have hp := Real.rpow_le_one hn bound (sub_nonneg.mpr hq.lt.le)
  refine (mul_le_mul_of_nonneg_right (abs_max_sub_max_le_max (|x|^q) |y| (|u|^q) |v|)
    (Real.rpow_nonneg hn (1-q))).trans ?_
  rw [max_mul_of_nonneg _ _ (Real.rpow_nonneg hn (1-q))]
  exact max_le ((power_gap hq x u).trans dx)
    ((mul_le_of_le_one_right (abs_nonneg _) hp).trans ((abs_abs_sub_abs_le y v).trans dy))

private theorem radius_max (_hq : Range q) (x y u v : ℝ) :
    (max |x| |u|)^q ≤ max |radius q x y| |radius q u v| := by
  rw [abs_of_nonneg (rad _ _ _), abs_of_nonneg (rad _ _ _)]
  rcases le_total |x| |u| with e|e
  · rw [max_eq_right e]
    exact (le_max_left _ _).trans (le_max_right _ _)
  rw [max_eq_left e]
  exact (le_max_left _ _).trans (le_max_left _ _)

private theorem ratio_gap (hq : Range q) (bound : max |x| |u| ≤ 1)
    (dx : |x-u| ≤ δ) (dy : |y-v| ≤ δ) :
    max |x| |u| * |ratio q x y - ratio q u v| ≤ 2*δ := by
  have hn : 0 ≤ max |x| |u| := (abs_nonneg x).trans (le_max_left _ _)
  have h := divide_diff (a := radius q x y) (c := radius q u v)
    (ratio_le q x y) (ratio_le q u v)
  rw [mul_ratio,mul_ratio,mul_one] at h
  have h1 := (mul_le_mul_of_nonneg_right (radius_max hq x y u v)
    (abs_nonneg _)).trans h
  have h2 := mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg hn (1-q))
  rw [mul_right_comm,split_pow hq hn,add_mul] at h2
  have h3 := (mul_le_of_le_one_right (abs_nonneg (y-v))
    (Real.rpow_le_one hn bound (sub_nonneg.mpr hq.lt.le))).trans dy
  linarith only [h2,h3,radius_gap hq bound dx dy]

private theorem keep_gap (hq : Range q) (bound : max |x| |u| ≤ 1)
    (dx : |x-u| ≤ δ) (dy : |y-v| ≤ δ) :
    max |x| |u| * |keep q x y - keep q u v| ≤ 4*δ := by
  have e : keep q x y - keep q u v =
      (ratio q x y-ratio q u v) * (-(ratio q x y+ratio q u v)) := by
    unfold keep; ring
  rw [e, abs_mul, abs_neg, ← mul_assoc]
  have h := (abs_add_le (ratio q x y) (ratio q u v)).trans
    (add_le_add (ratio_le _ _ _) (ratio_le _ _ _))
  have hn : 0 ≤ max |x| |u| := (abs_nonneg x).trans (le_max_left _ _)
  have hd := (abs_nonneg _).trans dx
  exact (mul_le_mul (ratio_gap hq bound dx dy) h (abs_nonneg _) (by positivity)).trans
    (by linarith)

private theorem coeff_gap (hq : Range q) (bound : max |x| |u| ≤ 1)
    (dx : |x-u| ≤ δ) (dy : |y-v| ≤ δ) :
    (max |x| |u|)^q * |coeff q x y - coeff q u v| ≤ 4*δ := by
  have cc (a b : ℝ) (e : |a| ≤ max |x| |u|) : |coeff q a b| ≤ (max |x| |u|)^(1-q) :=
    (coeff_le hq a b).trans (Real.rpow_le_rpow (abs_nonneg a) e (sub_nonneg.mpr hq.lt.le))
  have h := divide_diff (a := radius q x y) (c := radius q u v)
    (cc x y (le_max_left _ _)) (cc u v (le_max_right _ _))
  rw [mul_coeff, mul_coeff] at h
  have h1 := (mul_le_mul_of_nonneg_right (radius_max hq x y u v) (abs_nonneg _)).trans h
  have h2 := (prod_diff x (ratio q x y) u (ratio q u v)).trans
    (add_le_add ((mul_le_mul_of_nonneg_right (le_max_left _ _) (abs_nonneg _)).trans
      (ratio_gap hq bound dx dy))
      ((mul_le_of_le_one_right (abs_nonneg _) (ratio_le _ _ _)).trans dx))
  linarith only [h1,h2,radius_gap hq bound dx dy]

private theorem coeff_small (hq : Range q) (hx : |x| ≤ 1) (y : ℝ) :
    |x|^q * |coeff q x y| ≤ |y| := by
  have le : |x| ≤ radius q x y := by
    have s := Real.rpow_le_rpow_of_exponent_ge' (abs_nonneg x) hx hq.pos.le hq.lt.le
    rw [Real.rpow_one] at s
    exact s.trans (le_max_left _ _)
  calc
    _ ≤ radius q x y * |coeff q x y| := mul_le_mul_of_nonneg_right (le_max_left _ _) (abs_nonneg _)
    _ = |x| * |ratio q x y| := by
      rw [← abs_of_nonneg (rad q x y), ← abs_mul, mul_coeff, abs_mul]
    _ ≤ radius q x y * |ratio q x y| := mul_le_mul_of_nonneg_right le (abs_nonneg _)
    _ = |y| := by rw [← abs_of_nonneg (rad q x y), ← abs_mul, mul_ratio]

private theorem first_gap (hq : Range q) (bx : max |x| |u| ≤ 1) (by' : max |y| |v| ≤ 1)
    (dx : |x-u| ≤ δ) (dy : |y-v| ≤ δ) (dz : |z-w| ≤ δ) (ord : |u| ≤ |x|) :
    (max |x| |u|)^q * |first q x y z - first q u v w| ≤ 8*δ := by
  have hn : 0 ≤ max |x| |u| := (abs_nonneg x).trans (le_max_left _ _)
  have h := mul_le_mul_of_nonneg_left
    (prod_diff (coeff q x y) (keep q y z) (coeff q u v) (keep q v w)) (Real.rpow_nonneg hn q)
  rw [mul_add, ← mul_assoc, ← mul_assoc] at h
  have e : (max |x| |u|)^q * |coeff q x y| ≤ max |y| |v| := by
    rw [max_eq_left ord]
    exact (coeff_small hq ((le_max_left _ _).trans bx) y).trans (le_max_left _ _)
  have s := (mul_le_mul_of_nonneg_right e (abs_nonneg _)).trans (keep_gap hq by' dy dz)
  have t := (mul_le_of_le_one_right (mul_nonneg (Real.rpow_nonneg hn q) (abs_nonneg _))
    (keep_le q v w)).trans (coeff_gap hq bx dx dy)
  unfold first
  linarith only [h,s,t]


-- A term with a vanishing cutoff imposes no size condition on its factor.
private theorem supported_diff {a b c d F G : ℝ} (_hf : 0 ≤ F) (hg : 0 ≤ G)
    (hb : b ≠ 0 → |a| ≤ F) (hd : d ≠ 0 → |c| ≤ F) (h : |d| ≤ 1)
    (both : b ≠ 0 → d ≠ 0 → |a-c| ≤ G) : |a*b-c*d| ≤ F*|b-d| + G := by
  by_cases e : b = 0
  · subst b
    by_cases ed : d = 0
    · simp [ed,hg]
    simpa using (mul_le_mul_of_nonneg_right (hd ed) (abs_nonneg d)).trans
      (le_add_of_nonneg_right hg) |>.trans (le_refl _)
  by_cases ed : d = 0
  · subst d
    simpa [abs_mul] using (mul_le_mul_of_nonneg_right (hb e) (abs_nonneg b)).trans
      (le_add_of_nonneg_right hg)
  exact (prod_diff a b c d).trans (add_le_add
    (mul_le_mul_of_nonneg_right (hb e) (abs_nonneg _))
    ((mul_le_of_le_one_right (abs_nonneg _) h).trans (both e ed)))

private theorem rest_gap (hq : Range q) (bound : max |y| |v| ≤ 1)
    (dy : |y-v| ≤ δ) (dz : |z-w| ≤ δ) :
    |rest q y z - rest q v w| ≤ 6*δ*(max |y| |v|)^q := by
  let h := max |y| |v|
  have hn : 0 ≤ h := (abs_nonneg _).trans (le_max_left _ _)
  have hol : h ≤ h^q := by
    simpa using Real.rpow_le_rpow_of_exponent_ge' hn bound hq.pos.le hq.lt.le
  have hd := (abs_nonneg _).trans dy
  have hp := Real.rpow_nonneg hn q
  have sz (a b : ℝ) (ha : |a| ≤ h) (hb : keep q a b ≠ 0) : |b| ≤ h^q :=
    (support hb).trans (Real.rpow_le_rpow (abs_nonneg _) ha hq.pos.le)
  have sz' (a b : ℝ) (ha : |a| ≤ h) (hb : keep q a b ≠ 0) : |a*b| ≤ h*h^q := by
    rw [abs_mul]; exact mul_le_mul ha (sz a b ha hb) (abs_nonneg _) hn
  have both (ey : keep q y z ≠ 0) (_ev : keep q v w ≠ 0) : |y*z-v*w| ≤ 2*δ*h^q := by
    rw [mul_comm y, mul_comm v]
    have s := (prod_diff z y w v).trans (add_le_add
      (mul_le_mul (sz y z (le_max_left _ _) ey) dy (abs_nonneg _) hp)
      (mul_le_mul dz ((le_max_right |y| |v|).trans hol) (abs_nonneg _) hd))
    linarith only [s]
  have e := supported_diff (mul_nonneg hn hp) (by positivity : 0 ≤ 2*δ*h^q)
    (sz' y z (le_max_left _ _)) (sz' v w (le_max_right _ _)) (keep_le _ _ _) both
  have g := mul_le_mul_of_nonneg_right (keep_gap hq bound dy dz) hp
  unfold rest; change _ ≤ 6*δ*h^q
  change h * _ * h^q ≤ _ at g
  linarith only [e,g]

private theorem double_pow (hq : Range q) (hn : 0 ≤ H) (hh : H ≤ 1) :
    (H^q)^q ≤ H^(1-q) ∧ H^q*(H^q)^q ≤ H*H^(1-q) := by
  rw [← Real.rpow_mul hn]
  have a := hq.lt
  have b := hq.bal
  constructor
  · exact Real.rpow_le_rpow_of_exponent_ge' hn hh (by linarith) (by linarith)
  have e : H*H^(1-q) = H^(1+(1-q):ℝ) := by
    rw [Real.rpow_add_of_nonneg hn (by norm_num) (by linarith), Real.rpow_one]
  rw [e, ← Real.rpow_add_of_nonneg hn hq.pos.le (mul_self_nonneg _)]
  exact Real.rpow_le_rpow_of_exponent_ge' hn hh (by linarith) (by linarith)

private theorem rest_le (hq : Range q) (hn : 0 ≤ H) (hh : H ≤ 1)
    (hx : |x| ≤ H) (h : keep q x y ≠ 0) (z : ℝ) :
    |rest q y z| ≤ H*H^(1-q) := by
  by_cases hy : keep q y z = 0
  · simp only [rest,hy,mul_zero,abs_zero]; positivity
  have h1 := (support h).trans (Real.rpow_le_rpow (abs_nonneg _) hx hq.pos.le)
  have h2 := (support hy).trans (Real.rpow_le_rpow (abs_nonneg _) h1 hq.pos.le)
  unfold rest
  rw [abs_mul]
  refine (mul_le_of_le_one_right (abs_nonneg _) (keep_le _ _ _)).trans ?_
  rw [abs_mul]
  exact (mul_le_mul h1 h2 (abs_nonneg _) (by positivity)).trans (double_pow hq hn hh).2

private theorem middle_le (hq : Range q) (hx : |x| ≤ 1) (y z : ℝ) :
    |middle q x y z| ≤ |x|^(1-q) := by
  by_cases hx0 : x = 0
  · simp [middle,hx0, Real.zero_rpow (sub_pos.mpr hq.lt).ne']
  by_cases h : keep q x y = 0
  · simp only [middle,h,zero_mul,zero_div,abs_zero]; positivity
  apply le_of_mul_le_mul_left _ (abs_pos.mpr hx0)
  rw [← abs_mul, middle_mul hq, abs_mul]
  exact (mul_le_of_le_one_left (abs_nonneg _) (keep_le _ _ _)).trans
    (rest_le hq (abs_nonneg _) hx le_rfl h z)

private theorem middle_gap (hq : Range q) (bx : max |x| |u| ≤ 1) (by' : max |y| |v| ≤ 1)
    (dx : |x-u| ≤ δ) (dy : |y-v| ≤ δ) (dz : |z-w| ≤ δ) :
    (max |x| |u|)^q * |middle q x y z - middle q u v w| ≤ 11*δ := by
  let h := max |x| |u|
  have hn : 0 ≤ h := (abs_nonneg _).trans (le_max_left _ _)
  have hd := (abs_nonneg _).trans dy
  have hp := Real.rpow_nonneg hn (1-q)
  have le (a b c : ℝ) (ha : |a| ≤ h) : |middle q a b c| ≤ h^(1-q) :=
    (middle_le hq (ha.trans bx) b c).trans
      (Real.rpow_le_rpow (abs_nonneg _) ha (sub_nonneg.mpr hq.lt.le))
  have e := divide_diff (a := x) (c := u) (le x y z (le_max_left _ _))
    (le u v w (le_max_right _ _))
  rw [middle_mul hq, middle_mul hq, mul_comm (keep q x y), mul_comm (keep q u v)] at e
  have both (e1 : keep q x y ≠ 0) (e2 : keep q u v ≠ 0) :
      |rest q y z - rest q v w| ≤ 6*δ*h^(1-q) := by
    have m : max |y| |v| ≤ h^q := max_le
      ((support e1).trans (Real.rpow_le_rpow (abs_nonneg _) (le_max_left _ _) hq.pos.le))
      ((support e2).trans (Real.rpow_le_rpow (abs_nonneg _) (le_max_right _ _) hq.pos.le))
    have h1 := Real.rpow_le_rpow ((abs_nonneg y).trans (le_max_left _ _)) m hq.pos.le
    exact (rest_gap hq by' dy dz).trans
      (mul_le_mul_of_nonneg_left (h1.trans (double_pow hq hn bx).1) (by positivity))
  have e1 := supported_diff (mul_nonneg hn hp) (by positivity : 0 ≤ 6*δ*h^(1-q))
    (fun hy => rest_le hq hn bx (le_max_left _ _) hy z)
    (fun hv => rest_le hq hn bx (le_max_right _ _) hv w) (keep_le _ _ _) both
  rcases hn.eq_or_lt with hz|hz
  · change h^q * _ ≤ _
    rw [← hz, Real.zero_rpow hq.pos.ne',zero_mul]; positivity
  apply le_of_mul_le_mul_right _ (Real.rpow_pos_of_pos hz (1-q))
  rw [mul_right_comm,split_pow hq hn]
  have e2 := mul_le_mul_of_nonneg_right (keep_gap hq bx dx dy) hp
  have e3 := mul_le_mul_of_nonneg_right dx hp
  dsimp only [h] at *
  linarith only [e,e1,e2,e3]


private theorem convert_gap (hq : Range q) (hn : 0 ≤ H) (hd : 0 ≤ δ)
    {a b : ℝ} (ha : |a| ≤ H^(1-q)) (hb : |b| ≤ H^(1-q))
    (gap : H^q * |a-b| ≤ 11*δ) :
    |a-b| ≤ 11*δ^(1-q) := by
  rcases le_or_gt H δ with e|e
  · have m := Real.rpow_le_rpow hn e (sub_nonneg.mpr hq.lt.le)
    have h := (abs_sub a b).trans (add_le_add (ha.trans m) (hb.trans m))
    linarith only [h,Real.rpow_nonneg hd (1-q)]
  rcases hd.eq_or_lt with e0|e0
  · have hp := Real.rpow_pos_of_pos (hd.trans_lt e) q
    have h := le_of_mul_le_mul_left
      (show H^q * |a-b| ≤ H^q * 0 by simpa [← e0] using gap) hp
    exact h.trans (by positivity)
  apply le_of_mul_le_mul_left _ (Real.rpow_pos_of_pos e0 q)
  rw [mul_left_comm,split_pow hq hd]
  exact (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hd e.le hq.pos.le)
    (abs_nonneg _)).trans gap

def OnCube (f : ℝ → ℝ → ℝ → ℝ) (r K β : ℝ) : Prop :=
  ∀ x y z u v w δ : ℝ, |x| < r → |y| < r → |z| < r →
    |u| < r → |v| < r → |w| < r →
    |x-u| ≤ δ → |y-v| ≤ δ → |z-w| ≤ δ → |f x y z - f u v w| ≤ K*δ^β

theorem construction (hq : Range q) :
    OnCube (first q) 1 11 (1-q) ∧ OnCube (middle q) 1 11 (1-q) ∧
    OnCube (last q) 1 11 (1-q) := by
  have top {H : ℝ} (a b c : ℝ) (ha : |a| ≤ H) : |first q a b c| ≤ H^(1-q) := by
    unfold first
    rw [abs_mul]
    exact ((mul_le_of_le_one_right (abs_nonneg _) (keep_le _ _ _)).trans
      (coeff_le hq a b)).trans (Real.rpow_le_rpow (abs_nonneg a) ha (sub_nonneg.mpr hq.lt.le))
  constructor
  · intro x y z u v w δ hx hy _hz hu hv _hw dx dy dz
    have bx := max_le hx.le hu.le
    have by' := max_le hy.le hv.le
    have hd := (abs_nonneg _).trans dx
    apply convert_gap (H := max |x| |u|) hq ((abs_nonneg x).trans (le_max_left _ _)) hd
      (top _ _ _ (le_max_left _ _)) (top _ _ _ (le_max_right _ _))
    rcases le_total |u| |x| with e|e
    · linarith only [first_gap hq bx by' dx dy dz e,hd]
    rw [max_comm,abs_sub_comm]
    rw [max_comm] at bx by'
    rw [abs_sub_comm] at dx dy dz
    linarith only [first_gap hq bx by' dx dy dz e,hd]
  constructor
  · intro x y z u v w δ hx hy _hz hu hv _hw dx dy dz
    have a := sub_nonneg.mpr hq.lt.le
    exact convert_gap hq ((abs_nonneg x).trans (le_max_left _ _)) ((abs_nonneg _).trans dx)
      ((middle_le hq hx.le y z).trans (Real.rpow_le_rpow (abs_nonneg x) (le_max_left _ _) a))
      ((middle_le hq hu.le v w).trans (Real.rpow_le_rpow (abs_nonneg u) (le_max_right _ _) a))
      (middle_gap hq (max_le hx.le hu.le) (max_le hy.le hv.le) dx dy dz)
  intro x y z u v w δ _hx hy _hz _hu hv _hw _dx dy dz
  have a := sub_nonneg.mpr hq.lt.le
  have hd := (abs_nonneg _).trans dy
  exact convert_gap hq ((abs_nonneg y).trans (le_max_left _ _)) hd
    ((coeff_le hq y z).trans (Real.rpow_le_rpow (abs_nonneg y) (le_max_left _ _) a))
    ((coeff_le hq v w).trans (Real.rpow_le_rpow (abs_nonneg v) (le_max_right _ _) a))
    ((coeff_gap hq (max_le hy.le hv.le) dy dz).trans (by linarith only [hd]))

#print axioms Division.identity
#print axioms Division.construction

end Division
