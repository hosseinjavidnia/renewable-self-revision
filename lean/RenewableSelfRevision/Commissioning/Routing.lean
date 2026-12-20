import RenewableSelfRevision.Commissioning.Endpoint
noncomputable section
namespace RenewableSelfRevision.Commissioning.Routing
open Set Filter Topology Real Finset RenewableSelfRevision.Learning RenewableSelfRevision.Commit
open RenewableSelfRevision.Recovery RenewableSelfRevision.Recovery.Tape RenewableSelfRevision.Formation
open scoped Classical

variable {m T p h e : ℝ} {s : Bool} {V : Bool → Four}
def R (m T : ℝ) := Exchange.cover m T 1 10
def Q (b : Bool) : ℝ := if b then 0.05 else 0.95
def D := 0.95*0.05*log 19
def axis (m T : ℝ) (s b j : Bool) (x : ℝ) :=
  if j then R m T 0*routing ((if b then -1 else 1)*(1+sgn s*x)) else R m T x*Q b
def tang (m T : ℝ) (s b j : Bool) :=
  if j then R m T 0 * (D*((if b then -1 else 1)*sgn s)) else deriv (R m T) 0*Q b

theorem derivative (m T : ℝ) (s b j : Bool) :
    HasDerivAt (axis m T s b j) (tang m T s b j) 0 := by
  cases j
  · have hh := Exchange.cover_derivative m T 1 10 0
    rw [tang,R,hh.deriv]
    exact hh.mul_const _
  let a : ℝ := if b then -1 else 1
  have ha := (((hasDerivAt_id' (0:ℝ)).const_mul (sgn s)).const_add 1).const_mul a
  have hb : HasDerivAt (fun x => a*(1+sgn s*x)) (a*sgn s) 0 := by simpa using ha
  have hd : HasDerivAt routing D a := by
    have hh := Hardware.Threat.logistic a
    cases b <;>norm_num [a,lottery.1,lottery.2,D] at hh ⊢ <;>convert hh using 1
  exact (hd.comp_of_eq 0 hb (by simp)).const_mul _

def settings (m T : ℝ) (s : Bool) (p : ℝ) (V : Bool → Four) (j : Bool) (i : Fin 4) (x : ℝ) :=
  Learning.blend p (Exchange.mean (axis m T s false j x) (V false) i)
    (Exchange.mean (axis m T s true j x) (V true) i)
def table (m T : ℝ) (s : Bool) (p h : ℝ) (V : Bool → Four) : Axis.Cell → ℝ
  | (none,i) => settings m T s p V false i 0
  | (some (j,w),i) => settings m T s p V j i (if w then h else -h)
def J (m T : ℝ) (s : Bool) (p : ℝ) (V : Bool → Four) (j : Bool) (i : Fin 4) :=
  Learning.blend p (tang m T s false j * (1+V false i)) (tang m T s true j * (1+V true i))

theorem physical (m T : ℝ) (s : Bool) (p : ℝ) (V : Bool → Four) (j : Bool) (i : Fin 4) :
    HasDerivAt (settings m T s p V j i) (J m T s p V j i) 0 :=
  (((((derivative m T s false j).mul_const (1+V false i)).const_add (-1)).const_mul
    (1-p))).add ((((derivative m T s true j).mul_const (1+V true i)).const_add (-1)).const_mul p)

def exactTo (m T h e : ℝ) :=
  ∀ s b j, |Gauge.central (axis m T s b j) h-tang m T s b j| ≤ e/40

theorem step (m T : ℝ) (he : 0 < e) :
    ∃ h : ℚ, (h:ℝ) ∈ Ioo (0:ℝ) (1/2) ∧ exactTo m T h e := by
  have hi : ∀ᶠ h : ℝ in 𝓝[>] 0, exactTo m T h e := by
    apply eventually_all.mpr
    intro s
    apply eventually_all.mpr
    intro b
    apply eventually_all.mpr
    intro j
    filter_upwards [(Gauge.converge (derivative m T s b j)).eventually
      (Metric.ball_mem_nhds _ (show (0:ℝ)< e/40 by positivity))] with x hx
    simpa [Metric.mem_ball,Real.dist_eq] using hx.le
  obtain ⟨z,hz,hf⟩ := Metric.eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp hi)
  obtain ⟨h,h₀,h₁⟩ := exists_rat_btwn (lt_min hz (by norm_num : (0:ℝ) < 1/2))
  obtain ⟨hl,hu⟩ := lt_min_iff.mp h₁
  exact ⟨h,⟨h₀,hu⟩,hf (y:=(h:ℝ)) (by rw [Real.dist_eq,sub_zero,abs_of_pos h₀];exact hl) h₀⟩

theorem unbiased (he : 0 < e) (hp : p ∈ Icc (0:ℝ) 1) (hv : ∀ b i, V b i ∈ Ioc (0:ℝ) 1)
    (hh : exactTo m T h e) (s j : Bool) (i : Fin 4) :
    |Axis.differ (table m T s p h V) h j i-J m T s p V j i| ≤ e/20 := by
  have hh' (b : Bool) :
      |Gauge.central (axis m T s b j) h*(1+V b i) - tang m T s b j*(1+V b i)| ≤ e/20 := by
    rw [←sub_mul,abs_mul,abs_of_pos (by linarith [(hv b i).1] : 0 < 1+V b i)]
    exact (mul_le_mul (hh s b j) (by linarith [(hv b i).2] : 1+V b i ≤ 2)
      (by linarith [(hv b i).1]) (by positivity)).trans_eq (by ring)
  convert RenewableSelfRevision.Latches.convex_error hp (hh' false) (hh' true) using 2
  simp [Axis.differ,table,settings,Exchange.mean,Learning.blend,J,Gauge.central]
  ring

end RenewableSelfRevision.Commissioning.Routing
