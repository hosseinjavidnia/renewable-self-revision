import RenewableSelfRevision.HistoricalInformation.Extension
import Mathlib.MeasureTheory.Integral.DominatedConvergence

noncomputable section
namespace RenewableSelfRevision.HistoricalInformation
open Real Set MeasureTheory
variable {g : ℝ → ℝ} {a b h x y m k t : ℝ} {n : ℕ}

theorem cuts (μ : Measure ℝ) [IsFiniteMeasure μ] [NoAtoms μ] (hab : a ≤ b)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hu : x+y ≤ μ.real (Ioc a b)) :
    ∃ c ∈ Icc a b, ∃ d ∈ Icc c b, μ.real (Ioc a c) = x ∧ μ.real (Ioc c d) = y := by
  have cut {r s z : ℝ} (hr : r ≤ s) (hz : 0 ≤ z) (hs : z ≤ μ.real (Ioc r s)) :
      ∃ c ∈ Icc r s, μ.real (Ioc r c) = z := by
    have hc : ContinuousOn (fun c => μ.real (Ioc r c)) (Icc r s) := by
      apply ((integrable_const (μ:=μ) (1:ℝ)).continuous_primitive r).continuousOn.congr
      intro c h
      dsimp only
      rw [intervalIntegral.integral_of_le h.1,setIntegral_const,smul_eq_mul,mul_one]
    exact intermediate_value_Icc hr hc (show z ∈ Icc (μ.real (Ioc r r)) (μ.real (Ioc r s))
      from ⟨by simpa using hz,hs⟩)
  obtain ⟨c,hc,he⟩ := cut hab hx (by linarith)
  have ht : μ.real (Ioc a c) + μ.real (Ioc c b) = μ.real (Ioc a b) := by
    rw [←measureReal_union (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc,
      Ioc_union_Ioc_eq_Ioc hc.1 hc.2]
  obtain ⟨d,hd,hf⟩ := cut hc.2 hy (by linarith)
  exact ⟨c,hc,d,hd,he,hf⟩

theorem discrete (hz : g 0 = 0) (ha : ∀ i < n,g ((i+1:ℕ)*h) = g (i*h)+g h) :
    g (n*h) = n*g h := by
  induction n with
  | zero => simp [hz]
  | succ n ih =>
    rw [ha n (by omega),ih (fun i hi => ha i (by omega)),Nat.cast_succ,add_mul,one_mul]

def AddOn (g : ℝ → ℝ) (m : ℝ) :=
  ∀ x y,0 ≤ x → 0 ≤ y → x+y ≤ m → g (x+y) = g x+g y

theorem pieces (hz : g 0 = 0) (ha : AddOn g m) (hh : 0 ≤ h) (hn : n*h ≤ m) :
    g (n*h) = n*g h := by
  refine discrete hz (fun i hi => ?_)
  have hu : ((i:ℝ)+1)*h ≤ m :=
    (mul_le_mul_of_nonneg_right (by exact_mod_cast hi) hh).trans hn
  rw [Nat.cast_succ,add_mul,one_mul]
  exact ha _ _ (by positivity) hh (by linarith)

theorem lower_scale (hm : 0 < m) (hz : g 0 = 0) (ha : AddOn g m)
    (hg : MonotoneOn g (Icc 0 m)) (hx : x ∈ Icc (0:ℝ) m) :
    g m / m*x ≤ g x := by
  have hp : 0 ≤ g m := hz ▸ hg (left_mem_Icc.mpr hm.le) (right_mem_Icc.mpr hm.le) hm.le
  by_contra! h
  obtain ⟨n,hn⟩ := exists_nat_gt (g m / (g m / m*x-g x))
  have hd : 0 < g m / m*x-g x := by linarith
  have hn' := (div_nonneg hp hd.le).trans_lt hn
  rw [div_lt_iff₀ hd] at hn
  let c := m/(n:ℝ)
  have hc : 0 < c := div_pos hm hn'
  have he : n*c=m := mul_div_cancel₀ _ hn'.ne'
  let j := ⌊x/c⌋₊
  have hj : j*c ≤ x := (le_div_iff₀ hc).mp (Nat.floor_le (div_nonneg hx.1 hc.le))
  have hj' : x < ((j:ℝ)+1)*c := (div_lt_iff₀ hc).mp (Nat.lt_floor_add_one (x/c))
  have hjm := hj.trans hx.2
  have hw := hg ⟨by positivity,hjm⟩ hx hj
  rw [pieces hz ha hc.le hjm] at hw
  have hm' := pieces hz ha hc.le he.le
  rw [he] at hm'
  have hs : (g m/m)*c = g c := by
    apply mul_left_cancel₀ hn'.ne'
    rw [←hm',mul_left_comm,he,div_mul_cancel₀ _ hm.ne']
  have ht := mul_le_mul_of_nonneg_left hj'.le (div_nonneg hp hm.le)
  rw [mul_left_comm,hs] at ht
  have hh : g m/m*x-g x ≤ g c := by linarith
  linarith [mul_le_mul_of_nonneg_left hh hn'.le]

theorem scale (hm : 0 < m) (hz : g 0 = 0) (ha : AddOn g m)
    (hg : MonotoneOn g (Icc 0 m)) (hx : x ∈ Icc (0:ℝ) m) :
    g x = g m / m*x := by
  have hu := lower_scale hm hz ha hg (show m-x ∈ Icc (0:ℝ) m from
    ⟨by linarith [hx.2],by linarith [hx.1]⟩)
  have he := ha x (m-x) hx.1 (by linarith [hx.2]) (by linarith)
  rw [add_sub_cancel] at he
  exact le_antisymm (by linarith [div_mul_cancel₀ (g m) hm.ne']) (lower_scale hm hz ha hg hx)

theorem same_scale (ht : 0 < t) (he : a*t=b*t) : a=b := mul_right_cancel₀ ht.ne' he

end RenewableSelfRevision.HistoricalInformation
