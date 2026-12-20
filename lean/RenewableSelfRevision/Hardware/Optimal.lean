import RenewableSelfRevision.Hardware.Wet

open Real Set
noncomputable section
namespace RenewableSelfRevision.Hardware.Bearing

def mean (q : ℝ) (f : Bool → ℝ) := (1-q)*f false+q*f true

variable {b u v q : ℝ}

theorem advance (n : ℕ) :
    let V := runs b u v q n
    runs b u v q (n+1) false = b * mean q V ∧
    runs b u v q (n+1) true = (1-u)*b*V true+u*v*mean q V := by
  intro V
  simp [runs,flow,bern,next,draw,V,mean]; constructor <;> ring

def span (b v : ℝ) (V : Bool → ℝ) :=
  0 ≤ V false ∧ V false ≤ V true ∧ b*V true ≤ v*V false

theorem payment {f : Bool → ℝ} (h : span b v f) (hv : 0 ≤ v) (hq : q ∈ Icc (0:ℝ) 1) :
    f false ≤ mean q f ∧ mean q f ≤ f true ∧ b*f true ≤ v*mean q f := by
  unfold mean
  have he := mul_nonneg hq.1 (sub_nonneg.mpr h.2.1)
  have hz := mul_nonneg (sub_nonneg.mpr hq.2) (sub_nonneg.mpr h.2.1)
  exact ⟨by linarith,by linarith,h.2.2.trans (mul_le_mul_of_nonneg_left (by linarith) hv)⟩

theorem reserve_span (hb : 0 ≤ b) (hu : u ∈ Icc (0:ℝ) 1)
    (hv : b ≤ v) (hq : q ∈ Icc (0:ℝ) 1) (n : ℕ) : span b v (runs b u v q n) := by
  induction n with
  | zero => simp [span,runs,hv]
  | succ n ih =>
    obtain ⟨h0,h1⟩ := advance (b:=b) (u:=u) (v:=v) (q:=q) n
    obtain ⟨hl,hh,hp⟩ := payment ih (hb.trans hv) hq
    have hu' := sub_nonneg.mpr hu.2
    have hi := mul_le_mul_of_nonneg_left hp hu.1
    have hj := mul_le_mul_of_nonneg_left hp hu'
    have hm := mul_nonneg hb (ih.1.trans hl)
    rw [span,h0,h1]
    refine ⟨hm,?_,?_⟩
    · linarith [mul_le_mul_of_nonneg_left hh hb]
    rw [mul_left_comm v]
    exact mul_le_mul_of_nonneg_left (by linarith) hb

/-- Finite horizon with a public choice to bypass a trial on a full arrest.
Actions may use arbitrary memory. Granting perfect knowledge of the present
stock only enlarges the admissible set. -/
def bellman (b u v q : ℝ) : ℕ → Bool → ℝ
  | 0 => fun _ => 1
  | n+1 => fun i =>
    let f := bellman b u v q n
    if i then (1-u)*b*f true+u*max (b*f true) (v*mean q f)
    else b * mean q f

theorem optimal (hb : 0 ≤ b) (hu : u ∈ Icc (0:ℝ) 1)
    (hv : b ≤ v) (hq : q ∈ Icc (0:ℝ) 1) (n : ℕ) :
    bellman b u v q n = runs b u v q n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [bellman,ih]
    have he := (payment (reserve_span hb hu hv hq n) (hb.trans hv) hq).2.2
    obtain ⟨h0,h1⟩ := advance (b:=b) (u:=u) (v:=v) (q:=q) n
    ext i
    cases i <;> simp [h0,h1,max_eq_right he,mul_assoc]

end RenewableSelfRevision.Hardware.Bearing
