import RenewableSelfRevision.Learning.Witness

noncomputable section
namespace RenewableSelfRevision.Predictor
open Filter Topology Set Real Finset
open scoped Classical
open RenewableSelfRevision.Learning

variable {k h t : ℝ}

theorem repair_range (hk : 0 < k) (hh : 0 ≤ h) (ht : 0 < t) :
    repair k h t ∈ Ioo (0:ℝ) 1 := by
  constructor
  · rw [←repair_zero h t]
    exact repair_strict le_rfl hh ht hk
  rw [repair_eq k h t (by positivity)]
  have he : 0 ≤ 1 - exp (-((k+h)*t)) :=
    sub_nonneg.mpr (exp_le_one_iff.mpr (by exact neg_nonpos.mpr (by positivity)))
  exact (mul_le_of_le_one_left he ((div_le_one (by positivity)).mpr (by linarith))).trans_lt
    (sub_lt_self _ (exp_pos _))

theorem repair_tendsto {X : Type*} {l : Filter X} {r a b : X → ℝ}
    (hr : Tendsto r l (𝓝 k)) (ha : Tendsto a l (𝓝 h)) (hb : Tendsto b l (𝓝 t))
    (hh : 0 < k+h) : Tendsto (fun x => repair (r x) (a x) (b x)) l (𝓝 (repair k h t)) := by
  rw [repair_eq k h t hh]
  have he := hr.add ha
  have hx := (Real.continuous_exp.tendsto _).comp (he.mul hb).neg
  refine ((hr.div he hh.ne').mul (hx.const_sub 1)).congr' ?_
  filter_upwards [he.eventually (lt_mem_nhds hh)] with x hx
  exact (repair_eq _ _ _ hx).symm

theorem repair_large (hh : 0 ≤ h) (ht : 0 < t) :
    Tendsto (fun k => repair k h t) atTop (𝓝 1) := by
  have hh' : Tendsto (fun k => k+h) atTop atTop :=
    tendsto_atTop_mono (fun k => le_add_of_nonneg_right hh) tendsto_id
  have ha := tendsto_exp_neg_atTop_nhds_zero.comp (hh'.atTop_mul_const ht)
  have he := ((tendsto_const_nhds (x:=h)).div_atTop hh').const_sub 1
  have hs := he.mul (ha.const_sub 1)
  simp only [sub_zero,mul_one] at hs
  refine hs.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with k hk
  rw [repair_eq _ _ _ (by positivity),Function.comp_apply,sub_div' (by positivity : 0 < k+h).ne']
  ring

def chain : List (ℝ × ℝ × ℝ) → ℝ
  | [] => 1
  | (r,h,t)::l => ∫ s in (0:ℝ)..t, r*exp (-((r+h)*s))*chain l

theorem chain_step (r h t : ℝ) (l : List (ℝ × ℝ × ℝ)) :
    chain ((r,h,t)::l) = repair r h t * chain l := by
  rw [chain,intervalIntegral.integral_mul_const,repair]

structure Route where
  rate : ℝ
  loss : ℝ
  limit : ℝ
  positive : 0 < rate ∧ 0 < loss ∧ 0 < limit

def Route.value (x : Route) := repair x.rate x.loss x.limit
def Route.race (x : Route) := (x.rate,x.loss,x.limit)
def factor (x y : Route) := x.value*y.value

theorem Route.range (x : Route) : x.value ∈ Ioo (0:ℝ) 1 :=
  repair_range x.positive.1 x.positive.2.1.le x.positive.2.2

theorem factor_range (x y : Route) : factor x y ∈ Ioo (0:ℝ) 1 :=
  ⟨mul_pos x.range.1 y.range.1,
    (mul_le_of_le_one_right x.range.1.le y.range.2.le).trans_lt x.range.2⟩

theorem routes (d c s a v : Route) :
    chain [v.race,d.race,c.race] = factor d c*v.value ∧
    chain [s.race,v.race,a.race] = factor s a*v.value := by
  simp only [Route.race,chain_step,show chain [] = 1 from rfl,factor,Route.value]
  constructor <;> ring

end RenewableSelfRevision.Predictor

