import RenewableSelfRevision.Commissioning.Routing
noncomputable section
namespace RenewableSelfRevision.Commissioning.Routing
open Set Filter Topology Real Finset RenewableSelfRevision.Learning RenewableSelfRevision.Commit
open RenewableSelfRevision.Recovery RenewableSelfRevision.Recovery.Tape RenewableSelfRevision.Formation
open scoped Classical

variable {m T p e : ℝ} {s : Bool} {V : Bool → Four}
def G (e : ℝ) := 0.049*(e/128)*0.25
def I (K : ℕ) (j : Fin 4) : ℚ := if j = 0 then
    ((3*Exchange.due K+Exchange.reserve K:ℚ)+1)/(Exchange.capacity K+2) else 1
def endValue (K C : ℕ) (s b : Bool) :=
  Exchange.margins (Exchange.capacity K)
    (Exchange.residual (Exchange.due K) (Exchange.reserve K) C (xor s b))

theorem stored (K : ℕ) :
    real (I K) = Exchange.margins (Exchange.capacity K) (3*Exchange.due K+Exchange.reserve K) := by
  ext i
  by_cases hi : i = 0 <;>simp [real,I,Exchange.margins,hi]

variable {K C : ℕ} {h r : ℚ} {y : Readings} {F : Index → ℝ}
theorem alive (hc : C ≤ K) (s b : Bool) (i : Fin 4) :
    endValue K C s b i ∈ Ioc (0:ℝ) 1 := by
  apply Exchange.scale
  have ha := hc.trans (Exchange.limits K).1.le
  obtain ⟨_,_,_,_,_,h₁,h₂⟩ := Exchange.storage (Exchange.limits K).2.1 ha
    (le_refl (Exchange.capacity K)) (xor s b)
  omega

theorem positive (hc : C ≤ K) (hp : p ∈ Icc (0.995:ℝ) 1)
    (hr : R m T 0 ∈ Ioc (0.998:ℝ) 1)
    (hm : sampled F s r y) (hf : F ∘ board s = table m T s p h (endValue K C s)) :
    ∀ j, 0 < shortfall (real (I K)) (real (lower s r y)) j := by
  intro j
  let L := real (lower s r y)
  let A := real (I K) j
  have ha := hc.trans (Exchange.limits K).1.le
  have hx (b : Bool) : Exchange.mean (R m T 0*Q b) (endValue K C s b) j < A := by
    have hu : R m T 0 * Q b < 1 := by cases b <;>norm_num [Q] <;>linarith [hr.2]
    have hv := Exchange.paid_shortfall (Exchange.limits K).2.1 ha (le_refl (Exchange.capacity K))
      (xor s b) hu (fun _ => le_rfl) j
    rw [shortfall,lt_max_iff] at hv
    unfold A
    rw [stored]
    exact sub_pos.mp (hv.resolve_left (lt_irrefl _))
  have hl := (interval hm j).1
  rw [show F (board s (none,j)) = _ from congrFun hf (none,j),table,settings] at hl
  have h₁ := mul_lt_mul_of_pos_left (hx true) (show 0 < p by linarith [hp.1])
  have h₂ := mul_le_mul_of_nonneg_left (hx false).le (sub_nonneg.mpr hp.2)
  change 0 ≤ Learning.blend p (Exchange.mean (R m T 0*Q false) (endValue K C s false) j)
    (Exchange.mean (R m T 0*Q true) (endValue K C s true) j) - L j at hl
  unfold Learning.blend at hl
  apply lt_max_of_lt_right
  change 0 < A-L j
  linarith

theorem column (w : Four) (j : Bool) :
    Learning.gradient w (J m T s p V j) =
    -((1-p)*tang m T s false j*Exchange.volume w (V false)+
          p*tang m T s true j*Exchange.volume w (V true)) := by
  simp only [Learning.gradient,J,Learning.blend,Exchange.volume,mul_sum,←sum_add_distrib]
  congr 1
  exact sum_congr rfl fun _ _ => by ring

theorem calculated (hc : C ≤ K) (hp : p ∈ Icc (0.995:ℝ) 1)
    (hr : R m T 0 ∈ Ioc (0.998:ℝ) 1) (he : 0 < e)
    (hd : deriv (R m T) 0/R m T 0 ∈ Ioc (e/128) 0.0012)
    (hh : 0 < (h:ℝ)) (ht : exactTo m T h (G e))
    (hu : (risk s r y:ℝ) ∈ Icc (0.25:ℝ) 1)
    (hm : sampled F s r y) (hf : F ∘ board s = table m T s p h (endValue K C s))
    (hj : (r:ℝ) ≤ (h:ℝ)*(G e/40)) :
    Fit s r h y (I K) (J m T s p (endValue K C s)) (G e) := by
  let w := W s r y (I K)
  let u := (risk s r y:ℝ)
  let A := fun b => Exchange.volume w (endValue K C s b)
  have h0 : 0 < u := by unfold u;linarith [hu.1]
  have hq := positive hc hp hr hm hf
  have hsum := sum_pos (s:=Finset.univ) (fun i _ => hq i) univ_nonempty
  have hw : ∀ i, 0 < w i := fun i => div_pos (mul_pos h0 (hq i)) hsum
  have hs : ∑ i,w i = u := sum_weights _ _ hsum
  have ha (b) : A b ∈ Icc u (2*u) := by
    rw [←hs,mul_sum]
    constructor
    · exact sum_le_sum fun i _ => le_mul_of_one_le_right (hw i).le (by linarith [(alive hc s b i).1])
    apply sum_le_sum
    intro i _
    rw [mul_comm (w i)]
    exact mul_le_mul_of_nonneg_right (by linarith [(alive hc s b i).2]) (hw i).le
  have hh' : 0 < R m T 0 := by linarith [hr.1]
  have hl := exchange_direction hp h0 (ha true) (ha false) hr
    (by positivity : 0 < e/128) (Ioc_subset_Icc_self hd) (unit s)
  apply paid_fit hh ⟨by linarith [hu.1],hu.2⟩ hm _ _ hj
  · rw [column,column]
    change Direction (sgn s) (-((1-p)*tang m T s false false*A false + p*tang m T s true false*A true))
      (-((1-p)*tang m T s false true*A false + p*tang m T s true true*A true)) (G e)
    have h₁ : R m T 0 * (deriv (R m T) 0/R m T 0) = deriv (R m T) 0 :=
      mul_div_cancel₀ _ hh'.ne'
    dsimp only at hl
    rw [h₁] at hl
    have hu' : G e ≤ 0.049*(e/128)*u :=
      mul_le_mul_of_nonneg_left hu.1 (by positivity)
    have h₂ : 0 < G e := by unfold G;positivity
    have hk : Direction (sgn s) (-(deriv (R m T) 0*(0.05*p*A true+0.95*(1-p)*A false)))
        (sgn s*(R m T 0*D*(p*A true-(1-p)*A false))) (G e) :=
      ⟨hl.sign,h₂,hu'.trans_lt hl.scale,hl.tilt⟩
    convert hk using 1 <;>simp [tang,Q] <;>ring
  rw [hf]
  exact unbiased (by unfold G;positivity) ⟨by linarith [hp.1],hp.2⟩ (alive hc s) ht s

end RenewableSelfRevision.Commissioning.Routing
