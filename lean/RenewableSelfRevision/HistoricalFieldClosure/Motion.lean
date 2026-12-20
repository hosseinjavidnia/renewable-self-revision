import RenewableSelfRevision.HistoricalFieldClosure.Splice

/-! No-jump trajectories, including the phase-dependent transport offset. -/
noncomputable section
namespace RenewableSelfRevision.HistoricalFieldClosure
open MeasureTheory ProbabilityTheory Filter Set Topology Real
open scoped ENNReal
open scoped NNReal
open HistoricalFieldAudit
namespace Noise
variable (m : Mode)

def attenuation (t : ℝ) := exp (-m.a * t)
def term (w : Path) (t : ℝ) := attenuation m t * w (m.U t.toNNReal)
def move (c : ℝ) (w : Path) (s t y : ℝ) :=
  attenuation m (t-s) * (y+c/m.a-term m w s) + term m w t - c/m.a

@[fun_prop] theorem attenuation_cont : Continuous (attenuation m) := by
  unfold attenuation; fun_prop

theorem attenuate (s t : ℝ) :
    attenuation m (t-s) * attenuation m s = attenuation m t := by
  rw [attenuation,attenuation,attenuation,← exp_add]
  congr 1; ring

theorem move_formula (c : ℝ) (w : Path) (s t y : ℝ) :
    move m c w s t y = attenuation m (t-s) * (y+c/m.a) - c/m.a +
      attenuation m t * (w (m.U t.toNNReal) - w (m.U s.toNNReal)) := by
  unfold move term
  linear_combination - w (m.U s.toNNReal) * attenuate m s t

theorem move_start (c : ℝ) (w : Path) (s y : ℝ) : move m c w s s y = y := by
  simp [move,attenuation]

theorem move_restart (c : ℝ) (w : Path) (s u t y : ℝ) :
    move m c w u t (move m c w s u y) = move m c w s t y := by
  have he : attenuation m (t-u) * attenuation m (u-s) = attenuation m (t-s) := by
    rw [attenuation,attenuation,attenuation,← exp_add]
    congr 1; ring
  unfold move
  linear_combination (y+c/m.a-term m w s) * he

theorem initial (c : ℝ) (w : Ω) (h : brownian 0 w = 0) (t : ℝ≥0) (y : ℝ) :
    move m c (raw w) 0 t y = m.c t * (y+c/m.a) - c/m.a + m.Z t w := by
  have e : m.U 0 = 0 := by ext; simp [Mode.U]
  rw [move_formula,sub_zero,Real.toNNReal_coe,Real.toNNReal_zero,e]
  change m.c t * _ - _ + m.c t * (brownian (m.U t) w - brownian 0 w) = _
  rw [h,sub_zero]
  rfl

theorem move_past (s : ℝ≥0) (w v : Path) (c y : ℝ) {a b : ℝ} (ha : a ≤ s) (hb : b ≤ s) :
    move m c (join m s (w,v)) a b y = move m c w a b y := by
  rw [move_formula,move_formula,join_past _ _ _ _ (Real.toNNReal_le_iff_le_coe.mpr hb),
    join_past _ _ _ _ (Real.toNNReal_le_iff_le_coe.mpr ha),add_sub_add_right_eq_sub]

theorem move_future (s : ℝ≥0) (w v : Path) (c y : ℝ) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    move m c (join m s (w,v)) (a+s) (b+s) y = move m c v a b y := by
  have he : attenuation m (b+s) = attenuation m b * m.c s := by
    simp [attenuation,Mode.c,mul_add,exp_add]
  rw [move_formula,move_formula,add_sub_add_right_eq_sub,he,
    Real.toNNReal_add hb s.coe_nonneg,Real.toNNReal_add ha s.coe_nonneg,
    Real.toNNReal_coe,join_future,join_future]
  have h := (m.cpos s).ne'
  field_simp
  ring

@[fun_prop] theorem move_cont :
    Continuous (fun z : ℝ × Path × ℝ × ℝ × ℝ => move m z.1 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2) := by
  unfold move term; fun_prop

end Noise
end RenewableSelfRevision.HistoricalFieldClosure
