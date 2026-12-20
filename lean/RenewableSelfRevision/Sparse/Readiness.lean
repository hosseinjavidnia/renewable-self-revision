import RenewableSelfRevision.Sparse.Strict

/-! No `log 0` convention enters the loss. Vanishing numerator is
represented by positive infinity. Positive denominator is proved separately. -/
noncomputable section
namespace RenewableSelfRevision.Sparse
open Finset Matrix Relation Filter Real
open scoped Classical Topology
variable {S : Type*} [Fintype S] (D : Set S) (K : Matrix S S ℝ) (u : S → ℝ)

def loss (r s : ℝ) : EReal := if s = 0 then ⊤ else (log (r/s) : EReal)
def cost := loss (peak K u) (peak (mask D K) (keep D u))

variable [DecidableEq S]
def readiness (n : ℕ) :=
  ((u ᵥ* projection D) ⬝ᵥ ((K * projection D) ^ n *ᵥ 1)) / survival K u n

def rate (n : ℕ) (r : ℝ) : EReal := if r = 0 then ⊤ else ((-log r / n : ℝ) : EReal)

variable {K u}

theorem unused (nn : NN K) (hu : 0 ≤ u) (hp : 0 < peak K u) :
    (∀ n, 0 < survival K u n) ∧
    Tendsto (fun n : ℕ => rate n (readiness D K u n)) atTop (𝓝 (cost D K u)) := by
  refine ⟨survives nn hu hp,?_⟩
  have hn := mask_nn D nn
  have hk := keep_nn D hu
  simp only [readiness,←numerator,cost,loss]
  rcases (peak_nn (mask D K) (keep D u)).eq_or_lt with hz|hh
  · rw [if_pos hz.symm]
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop (Fintype.card S)] with n h
    simp [rate,zero_peak hn hk hz.symm _ h]
  rw [if_neg hh.ne',log_div hp.ne' hh.ne']
  have ht := EReal.tendsto_coe.mpr ((growth nn hu hp).sub (growth hn hk hh))
  apply ht.congr'
  filter_upwards with n
  have h := survives nn hu hp n
  have h' := survives hn hk hh n
  rw [rate,if_neg (div_pos h' h).ne',log_div h'.ne' h.ne',neg_sub,sub_div]

omit [DecidableEq S] in
theorem zero_cost (nn : NN K) (hp : 0 < peak K u) :
    cost D K u = 0 ↔ retained D K u := by
  rw [retained_iff D nn hp,cost,loss]
  rcases (peak_nn (mask D K) (keep D u)).eq_or_lt with hz|hh
  · simp [←hz,hp.ne]
  rw [if_neg hh.ne']
  constructor
  · intro h
    by_contra he
    have hg := one_lt_div hh |>.mpr ((mask_peak_le D nn u).lt_of_ne he)
    exact (EReal.coe_pos.mpr (log_pos hg)).ne' h
  intro h
  simp [h,hp.ne']

omit [DecidableEq S] in
theorem positive_cost (nn : NN K) (hp : 0 < peak K u) :
    0 < cost D K u ↔ ¬ retained D K u := by
  rw [←zero_cost D nn hp]
  refine ⟨fun h => h.ne',fun h => ?_⟩
  have he := mt (retained_iff D nn hp).mpr (mt (zero_cost D nn hp).mpr h)
  rw [cost,loss]
  rcases (peak_nn (mask D K) (keep D u)).eq_or_lt with hz|hh
  · rw [if_pos hz.symm]; simp
  rw [if_neg hh.ne']
  exact EReal.coe_pos.mpr (log_pos ((one_lt_div hh).mpr ((mask_peak_le D nn u).lt_of_ne he)))

end RenewableSelfRevision.Sparse
