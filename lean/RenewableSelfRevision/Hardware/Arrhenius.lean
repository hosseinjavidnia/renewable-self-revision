import RenewableSelfRevision.Hardware.Eight

open Set Real MeasureTheory ProbabilityTheory
open scoped Classical
noncomputable section
namespace RenewableSelfRevision.Hardware

def activated (ν β B : ℝ) := ν * exp (-(β*B))
def cutoff (ν β r B : ℝ) := β⁻¹ * log (ν/r) - B

variable {ν β r B x y : ℝ}

theorem threshold (hn : 0 < ν) (hb : 0 < β) (hr : 0 < r) :
    (r ≤ activated ν β (B+x) ↔ x ≤ cutoff ν β r B) ∧
    (r < activated ν β (B+x) ↔ x < cutoff ν β r B) := by
  rw [activated,cutoff,exp_neg,←div_eq_mul_inv,le_div_iff₀ (exp_pos _),lt_div_iff₀ (exp_pos _),
    mul_comm r, ←le_div_iff₀ hr, ←lt_div_iff₀ hr, ←le_log_iff_exp_le (div_pos hn hr),
    ←lt_log_iff_exp_lt (div_pos hn hr), le_sub_iff_add_le,lt_sub_iff_add_lt,
    le_inv_mul_iff₀ hb,lt_inv_mul_iff₀ hb,add_comm x B]
  exact ⟨Iff.rfl,Iff.rfl⟩

theorem rate_band (hn : 0 < ν) (hb : 0 < β) (hr : 0 < r) (hx : 0 ≤ x)
    (hp : x ≤ cutoff ν β r B) :
    activated ν β (B+x) ∈ Icc r (activated ν β B) :=
  ⟨(threshold hn hb hr).1.mpr hp, mul_le_mul_of_nonneg_left (exp_le_exp.mpr
    (neg_le_neg (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hx) hb.le))) hn.le⟩

theorem catalytic (hn : 0 < ν) (hb : 0 < β) (h : x < y) :
    0 < activated ν β y ∧ activated ν β y < activated ν β x :=
  ⟨mul_pos hn (exp_pos _), mul_lt_mul_of_pos_left
    (exp_lt_exp.mpr (neg_lt_neg (mul_lt_mul_of_pos_left h hb))) hn⟩

namespace Fields

variable {I Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (f : I × Bool → Ω → ℝ) (u : I → ℝ)

def accepted (i : I) := {ω | f (i,false) ω + f (i,true) ω ≤ u i}
def block (s : Finset I) := s ×ˢ (Finset.univ : Finset Bool)

def inside (s : Finset I) (i : s) (b : Bool) : block s := ⟨(i,b),by simp [block]⟩

def good (s : Finset I) : Set (block s → ℝ) :=
  ⋂ i : s, {z | z (inside s i false) + z (inside s i true) ≤ u i}

theorem observed (s : Finset I) : MeasurableSet (good u s) :=
  MeasurableSet.iInter fun i => measurableSet_le
    ((measurable_pi_apply (inside s i false)).add (measurable_pi_apply (inside s i true))) measurable_const

omit [MeasurableSpace Ω] in
theorem joint (s : Finset I) :
    (fun ω (i : block s) => f i.1 ω) ⁻¹' good u s = ⋂ i ∈ s, accepted f u i := by
  ext ω
  simp [good,inside,accepted]

variable [IsProbabilityMeasure μ]

def generated (hf : ∀ i, Measurable (f i)) (hi : iIndepFun f μ) : Marks I μ where
  hit := accepted f u
  meas _ := measurableSet_le ((hf _).add (hf _)) measurable_const
  indep := by
    refine (iIndepSet_iff_meas_biInter
      (fun i => (show MeasurableSet (accepted f u i) from
        measurableSet_le ((hf _).add (hf _)) measurable_const))).mpr ?_
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i s h ih =>
      have hd : Disjoint (block {i}) (block s) := by
        simp [Finset.disjoint_left,block,h]
      have hp := iIndepFun.indepFun_finset _ _ hd hi hf
      have hh := hp.measure_inter_preimage_eq_mul _ _ (observed u _) (observed u _)
      rw [joint,joint] at hh
      simp only [Finset.set_biInter_singleton] at hh
      rw [Finset.set_biInter_insert, Finset.prod_insert h,←ih,hh]

open Compatibility

variable {V E : Type*}

def choose (ν β r B : ℝ) : Key V E → ℝ
  | .inl _ => cutoff ν β r B
  | .inr _ => 0

/-- Vertex signs may be independent Bernoulli marks represented by
one signed coordinate and a constant second coordinate. -/
theorem ensemble (F : Key V E × Bool → Ω → ℝ)
    (hf : ∀ i, Measurable (F i)) (hi : iIndepFun F μ)
    (hn : 0 < ν) (hb : 0 < β) (hr : 0 < r)
    (cdf : ℝ → ℝ) (hc : ∀ (i : Reaction V E) (x : ℝ),
      μ.real {ω | F (.inl i,false) ω + F (.inl i,true) ω ≤ x} = cdf x) :
    let M := generated F (choose ν β r B) hf hi
    let p := cdf (cutoff ν β r B)
    Bands M p p ∧ ∀ i : Reaction V E,
      M.hit (.inl i) = {ω | r ≤ activated ν β (B + (F (.inl i,false) ω + F (.inl i,true) ω))} := by
  intro M p
  constructor
  · intro i
    exact ⟨(hc i _).symm.le,(hc i _).le⟩
  intro i
  ext ω
  simp [M,generated,accepted,choose,(threshold hn hb hr).1]

end Fields

end RenewableSelfRevision.Hardware
