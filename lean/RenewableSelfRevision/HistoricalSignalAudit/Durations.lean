import RenewableSelfRevision.HistoricalInformation.ClockClass

noncomputable section
namespace RenewableSelfRevision.HistoricalSignalAudit.Duration
open HistoricalInformation Real Set

/-- Finite concatenations actually allowed by a calibration class. -/
inductive Total (a : ℝ) (adjacent : ℝ → ℝ → Prop) : ℝ → Prop
  | piece {x} : x ∈ Icc (0:ℝ) a → Total a adjacent x
  | append {x y} : Total a adjacent x → Total a adjacent y → adjacent x y → Total a adjacent (x+y)

theorem joined {g : ℝ → ℝ} {a : ℝ} (ha : 0 < a) (hz : g 0=0)
    (hg : MonotoneOn g (Icc 0 a)) (h : AddOn g a)
    {R : ℝ → ℝ → Prop} (hu : ∀ x y,R x y → g (x+y) = g x + g y)
    {z : ℝ} (ht : Total a R z) : g z = g a / a*z := by
  induction ht with
  | piece hx => exact scale ha hz h hg hx
  | append _ _ hr ix iy => rw [hu _ _ hr,ix,iy,mul_add]

/-- Every pair in the advertised unit interval can be adjacent, while a
separate longer atom need not be a concatenation of these measured pieces. -/
def bend (x : ℝ) := x+max 0 (x-2)

theorem isolated :
    Continuous bend ∧ Monotone bend ∧ bend 0=0 ∧
    (∀ x ∈ Icc (0:ℝ) 1,∀ y ∈ Icc (0:ℝ) 1,bend (x+y)=bend x+bend y) ∧
    ¬∃ k : ℝ,bend 1=k*1 ∧ bend 3=k*3 := by
  refine ⟨by unfold bend;fun_prop,fun x y h => add_le_add h (max_le_max le_rfl
    (sub_le_sub h le_rfl)),by norm_num [bend],?_,?_⟩
  · intro x hx y hy
    simp [bend,max_eq_left (show x-2 ≤ 0 by linarith [hx.2]),
      max_eq_left (show y-2 ≤ 0 by linarith [hy.2]),
      max_eq_left (show x+y-2 ≤ 0 by linarith [hx.2,hy.2])]
  rintro ⟨k,h1,h3⟩
  norm_num [bend] at h1 h3
  linarith

def mixed (x : ℝ) := x+min 1 (max 0 (x-1))

theorem mixedLaw {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) (atom : Bool) :
    mixed (x + if atom then 2 else 0) = x + if atom then 3 else 0 := by
  cases atom
  · simp [mixed,max_eq_left (show x-1 ≤ 0 by linarith [hx.2])]
  simp [mixed,min_eq_left (show 1 ≤ max 0 (x+2-1) by
    exact le_max_of_le_right (by linarith [hx.1]))]
  ring

theorem conflict :
    Continuous mixed ∧ Monotone mixed ∧ mixed 0=0 ∧
    ¬∃ k : ℝ,mixed 1=k*1 ∧ mixed 2=k*2 := by
  refine ⟨by unfold mixed;fun_prop,fun x y h => add_le_add h (min_le_min le_rfl
    (max_le_max le_rfl (sub_le_sub h le_rfl))),by norm_num [mixed],?_⟩
  rintro ⟨k,h1,h2⟩
  norm_num [mixed] at h1 h2
  linarith

theorem represented {g : ℝ → ℝ} {h : ℝ} (hh : 0 < h) (hz : g 0=0)
    (hg : 0 ≤ g h) (ha : ∀ i : ℕ,g ((i+1:ℕ)*h) = g (i*h)+g h) :
    ∃ k : ℝ,0 ≤ k ∧ ∀ j : ℕ,g (j*h)=k*(j*h) :=
  ⟨g h/h,div_nonneg hg hh.le,fun j => by
    rw [discrete hz (fun i _ => ha i),mul_left_comm,div_mul_cancel₀ _ hh.ne']⟩

end RenewableSelfRevision.HistoricalSignalAudit.Duration
