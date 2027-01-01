module
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

/-! Exact largest minimum of three counters. No discretisation of the moves. -/
namespace BlueSkies.Growth

structure Triple where
  x : ℝ
  y : ℝ
  z : ℝ

def total (p : Triple) := p.x + p.y + p.z

def Ordered (p : Triple) : Prop := 0 ≤ p.x ∧ p.x ≤ p.y ∧ p.y ≤ p.z

/-- Insert v into the sorted pair a ≤ b. -/
def ins (v a b : ℝ) : Triple := ⟨min v a, min (max v a) b, max v b⟩

/-- Starting from ordered counters, increase one by any amount up to the
smaller other counter and sort again. -/
def Step (p q : Triple) : Prop :=
  Ordered p ∧ ∃ u : ℝ, 0 ≤ u ∧
    ((u ≤ p.y ∧ q = ins (p.x + u) p.y p.z) ∨
     (u ≤ p.x ∧ q = ins (p.y + u) p.x p.z) ∨
     (u ≤ p.x ∧ q = ins (p.z + u) p.x p.y))

structure Bounds (p q : Triple) : Prop where
  ord : Ordered q
  first : q.x ≤ p.y
  middle : q.y ≤ min p.z (p.x + p.y)
  last : q.z ≤ p.x + p.z
  pair : q.y + q.z ≤ total p
  sum : total q ≤ total p + p.y
  cases : q.z ≤ max p.z (p.x + p.y) ∨ (q.x ≤ p.x ∧ q.x + q.y ≤ p.x + p.y)

theorem bounds {p q : Triple} (h : Step p q) : Bounds p q := by
  rcases h with ⟨⟨hx, hy, hz⟩, u, hu, ⟨hl, rfl⟩ | ⟨hl, rfl⟩ | ⟨hl, rfl⟩⟩
  all_goals
    constructor <;> simp only [ins, Ordered, total, min_def, max_def] <;> grind


theorem twoMiddle {p q r : Triple} (h : Bounds p q) (k : Bounds q r) :
    r.y ≤ max p.z (p.x + p.y) := by
  rcases h.cases with h' | h'
  · exact k.middle.trans ((min_le_left _ _).trans h')
  · exact k.middle.trans ((min_le_right _ _).trans (h'.2.trans (le_max_right _ _)))

structure Envelope (a b c : ℝ) (p : Triple) : Prop where
  first : p.x ≤ a
  second : p.y ≤ b
  third : min p.z (p.x+p.y) ≤ c
  fourth : p.z ≤ a+b
  fifth : p.z+p.x ≤ b+c

theorem four {v w p q r : Triple} {s : ℝ}
    (hv : Ordered v) (hs : total v = 2*s)
    (f : Bounds v w) (g : Bounds w p) (h : Bounds p q) (k : Bounds q r) :
    Envelope (2*s) (2*s) (3*s) r := by
  obtain ⟨vx,vy,vz⟩ := hv
  have wy : w.y ≤ s := by
    have t := f.middle
    unfold total at hs
    rcases le_total v.z (v.x + v.y) with hl | hl
    · linarith [t.trans (min_le_left _ _)]
    · linarith [t.trans (min_le_right _ _)]
  have vs : v.y ≤ s := by unfold total at hs; linarith
  have wt : total w ≤ 3*s := by linarith [f.sum]
  have pp : p.x + p.y ≤ 2*s := by
    linarith [g.first,g.middle.trans (min_le_left _ _),f.pair]
  have pz : p.z ≤ 2*s := by linarith [g.last,f.pair,f.ord.2.1]
  have pt : total p ≤ 4*s := by linarith [g.sum]
  have qy := h.middle.trans ((min_le_left _ _).trans pz)
  have qp : q.x + q.y ≤ 3*s := by
    linarith [h.first,h.middle.trans (min_le_left _ _),g.pair]
  have qz : q.z ≤ 3*s := by
    have px : p.x ≤ s := g.first.trans wy
    linarith [h.last]
  have qt : total q ≤ 5*s := by
    have t : total p + p.y ≤ 5*s := by
      have yz := g.pair.trans wt
      unfold total
      linarith
    exact h.sum.trans t
  have rx := k.first.trans qy
  have ry := (twoMiddle h k).trans (max_le pz pp)
  have rz : r.z ≤ 4*s := by linarith [k.last,h.pair,h.ord.2.1]
  refine ⟨rx, ry, ?_, by linarith, ?_⟩
  · rcases k.cases with hl | hl
    · exact (min_le_left _ _).trans (hl.trans (max_le qz qp))
    · exact (min_le_right _ _).trans (hl.2.trans qp)
  · rcases k.cases with hl | hl
    · linarith [hl.trans (max_le qz qp)]
    · unfold total at qt
      linarith [k.last,hl.1,h.ord.2.1]

theorem advance {p q : Triple} {a b c : ℝ} (h : Envelope a b c p)
    (hbc : b ≤ c) (step : Step p q) : Envelope b c (a+b) q := by
  have k := bounds step
  refine ⟨k.first.trans h.second, k.middle.trans h.third, ?_, ?_, ?_⟩
  · rcases k.cases with hl | hl
    · exact (min_le_left _ _).trans (hl.trans (max_le h.fourth (add_le_add h.first h.second)))
    · exact (min_le_right _ _).trans (hl.2.trans (add_le_add h.first h.second))
  · linarith [h.fifth,k.last]
  · rcases k.cases with hl | hl
    · linarith [hl.trans (max_le h.fourth (add_le_add h.first h.second)), k.first, h.second]
    · linarith [k.last,hl.1,h.first,h.fifth]


def Run (v : Triple) : ℕ → Triple → Prop
  | 0, p => p = v
  | n+1, p => ∃ q, Run v n q ∧ Step q p

/-- Index 0 is the paper's fourth step. -/
def pad : ℕ → Triple
  | 0 => ⟨2,2,3⟩
  | n+1 => ⟨(pad n).y, (pad n).z, (pad n).x + (pad n).y⟩

def scale (s : ℝ) (p : Triple) : Triple := ⟨p.x*s,p.y*s,p.z*s⟩

theorem pad_ok (n : ℕ) : Ordered (pad n) ∧ (pad n).z ≤ (pad n).x + (pad n).y ∧
    2 ≤ (pad n).x := by
  induction n with
  | zero => simp [pad,Ordered]; norm_num
  | succ n ih =>
    obtain ⟨⟨h1,h2,h3⟩,h4,h5⟩ := ih
    rw [pad]
    simp only [Ordered]
    exact ⟨⟨h1.trans h2,h3,h4⟩,by linarith,h5.trans h2⟩

theorem recurrence (n : ℕ) :
    (pad (n+3)).x = (pad n).x + (pad (n+1)).x := by
  simp only [pad]

theorem envelope {v p : Triple} (n : ℕ) {s : ℝ} (h : Run v (n+4) p)
    (hv : Ordered v) (ht : total v = 2*s) (hs : 0 ≤ s) :
    Envelope ((pad n).x*s) ((pad n).y*s) ((pad n).z*s) p := by
  induction n generalizing p with
  | zero =>
    simp only [Run] at h
    rcases h with ⟨q, ⟨p', ⟨w, ⟨u, rfl,f⟩,g⟩,j⟩,k⟩
    exact four hv ht (bounds f) (bounds g) (bounds j) (bounds k)
  | succ n ih =>
    rcases h with ⟨q, r, step⟩
    have bp := ih r
    rw [pad]
    simp only [add_mul]
    exact advance bp (mul_le_mul_of_nonneg_right (pad_ok n).1.2.2 hs) step


theorem full {a b c : ℝ} (h : Ordered ⟨a,b,c⟩) (hc : c ≤ a + b) :
    Step ⟨a,b,c⟩ ⟨b,c,a+b⟩ := by
  simp only [Ordered] at h
  refine ⟨h,b,h.1.trans h.2.1, Or.inl ⟨le_rfl, ?_⟩⟩
  have bs : b ≤ a+b := by linarith [h.1]
  simp only [ins, min_eq_right bs, max_eq_left bs, min_eq_right hc, max_eq_left hc]

theorem attain (n : ℕ) {s : ℝ} (hs : 0 ≤ s) :
    Run ⟨0,s,s⟩ (n+4) (scale s (pad n)) := by
  induction n with
  | zero =>
    have h₁ : Step ⟨0,s,s⟩ ⟨s,s,s⟩ := by
      simpa using full (a:=0) (b:=s) (c:=s) (by simp [Ordered,hs]) (by simp)
    have h₂ : Step ⟨s,s,s⟩ ⟨s,s,s+s⟩ := full (by simp [Ordered,hs]) (by linarith)
    have h₃ : Step ⟨s,s,s+s⟩ ⟨s,s+s,s+s⟩ := full (by simp [Ordered,hs]) le_rfl
    have h₄ : Step ⟨s,s+s,s+s⟩ ⟨s+s,s+s,s+(s+s)⟩ :=
      full (by simp [Ordered,hs]) (by linarith)
    have he : scale s (pad 0) = ⟨s+s,s+s,s+(s+s)⟩ := by
      simp only [scale,pad]; congr 1 <;> ring
    rw [he]
    exact ⟨_,⟨_,⟨_,⟨_,rfl,h₁⟩,h₂⟩,h₃⟩,h₄⟩
  | succ n ih =>
    refine ⟨_, ih, ?_⟩
    obtain ⟨⟨h₁,h₂,h₃⟩,h₄,_⟩ := pad_ok n
    rw [pad]
    simp only [scale,add_mul]
    apply full
    · exact ⟨mul_nonneg h₁ hs,mul_le_mul_of_nonneg_right h₂ hs,mul_le_mul_of_nonneg_right h₃ hs⟩
    · simpa only [add_mul] using mul_le_mul_of_nonneg_right h₄ hs

/-- Both directions of the growth lemma for any real nonnegative initial sum. -/
theorem sharp (n : ℕ) (S : ℝ) (hs : 0 ≤ S) :
    IsGreatest {m : ℝ | ∃ p q, Ordered p ∧ total p = S ∧ Run p (n+4) q ∧ q.x = m}
      ((pad n).x * (S/2)) := by
  have hh : 0 ≤ S/2 := by linarith
  constructor
  · exact ⟨⟨0,S/2,S/2⟩,_,by simp [Ordered,hh],by simp only [total]; ring,attain n hh,rfl⟩
  · rintro _ ⟨v,p,hv,ht,h,rfl⟩
    exact (envelope n h hv (by linarith) hh).first


/-- Saturating all three coordinates at a common cap preserves legality. -/
def cap (c : ℝ) (p : Triple) : Triple := ⟨min p.x c,min p.y c,min p.z c⟩

theorem cap_step {p q : Triple} {c : ℝ} (hc : 0 ≤ c) (h : Step p q) :
    Step (cap c p) (cap c q) := by
  obtain ⟨⟨hx,hy,hz⟩,u,hu,h⟩ := h
  refine ⟨by simp only [Ordered,cap,min_def]; grind, ?_⟩
  rcases h with ⟨ha,rfl⟩|⟨ha,rfl⟩|⟨ha,rfl⟩
  · refine ⟨min (p.x+u) c - min p.x c, ?_, Or.inl ⟨?_,?_⟩⟩
    all_goals simp only [ins,cap,Triple.mk.injEq,min_def,max_def]; grind
  · refine ⟨min (p.y+u) c - min p.y c, ?_, Or.inr (Or.inl ⟨?_,?_⟩)⟩
    all_goals simp only [ins,cap,Triple.mk.injEq,min_def,max_def]; grind
  · refine ⟨min (p.z+u) c - min p.z c, ?_, Or.inr (Or.inr ⟨?_,?_⟩)⟩
    all_goals simp only [ins,cap,Triple.mk.injEq,min_def,max_def]; grind

theorem cap_run {p q : Triple} {n : ℕ} {c : ℝ} (hc : 0 ≤ c) (h : Run p n q) :
    Run (cap c p) n (cap c q) := by
  induction n generalizing q with
  | zero => exact congrArg (cap c) h
  | succ n ih =>
    rcases h with ⟨v,r,l⟩
    exact ⟨_,ih r,cap_step hc l⟩

theorem ordered_last {p q : Triple} {n : ℕ} (h : Run p n q) (hp : Ordered p) :
    Ordered q := by
  cases n with
  | zero => simpa [show q = p from h]
  | succ n =>
    rcases h with ⟨_,_,l⟩
    exact (bounds l).ord


/-- Relaxed dual after the prices have been converted to counters. -/
def terminalTotals (n : ℕ) : Set ℝ := {b | ∃ p q, Ordered p ∧ Run p (n+4) q ∧
    1 + total p ≤ 2*(q.x+q.y) ∧ total q = b}

theorem lower_algebra {x y z S P : ℝ} (hP : 2 ≤ P) (hxy : x ≤ y) (hyz : y ≤ z)
    (h : x ≤ P*(S/2)) (ht : 1 + S ≤ 2*(x+y)) :
    3*P/(4*P-2) ≤ x+y+z := by
  apply (div_le_iff₀ (by linarith : 0 < 4*P-2)).2
  have h₁ := mul_le_mul_of_nonneg_left ht (show 0 ≤ P by linarith)
  have h₂ := mul_le_mul_of_nonneg_left hxy (show 0 ≤ 2*P-4 by linarith)
  have h₃ := mul_le_mul_of_nonneg_left hyz (show 0 ≤ 4*P-2 by linarith)
  linarith

/-- The optimal value of the counter relaxation, including its witness. -/
theorem dual_minimum (n : ℕ) :
    IsLeast (terminalTotals n) (3*(pad n).x/(4*(pad n).x-2)) := by
  obtain ⟨⟨_,xy,yz⟩,_,hp⟩ := pad_ok n
  constructor
  · let P := (pad n).x
    let s := 1/(4*P-2)
    have hd : 0 < 4*P-2 := by unfold P; linarith
    have hs : 0 < s := one_div_pos.mpr hd
    have hps : s ≤ P*s := le_mul_of_one_le_left hs.le (by unfold P; linarith)
    have path := cap_run (hs.le.trans hps) (attain n hs.le)
    have hq : cap (P*s) (scale s (pad n)) = ⟨P*s,P*s,P*s⟩ := by
      simp only [cap,scale,P,min_self,min_eq_right (mul_le_mul_of_nonneg_right xy hs.le),
        min_eq_right (mul_le_mul_of_nonneg_right (xy.trans yz) hs.le)]
    have start : cap (P*s) ⟨0,s,s⟩ = ⟨0,s,s⟩ := by
      simp [cap,min_eq_left hps,min_eq_left (hs.le.trans hps)]
    rw [start,hq] at path
    refine ⟨_,_,⟨le_rfl,hs.le,le_rfl⟩,path,?_,?_⟩
    · have eqn : s * (4*P-2) = 1 := div_mul_cancel₀ 1 hd.ne'
      simp only [total]; linarith
    · change P*s + P*s + P*s = 3*P/(4*P-2)
      unfold s
      ring
  · rintro _ ⟨p,q,po,path,h,rfl⟩
    have qo := ordered_last path po
    have pos : 0 ≤ total p := by unfold total; unfold Ordered at po; grind
    have hq := envelope n path po (show total p = 2*(total p/2) by ring) (by linarith)
    exact lower_algebra hp qo.2.1 qo.2.2 hq.first h

end BlueSkies.Growth
