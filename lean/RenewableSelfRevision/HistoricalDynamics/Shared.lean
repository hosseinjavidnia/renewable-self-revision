import RenewableSelfRevision.HistoricalDynamics.Laplace
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.FieldSimp

noncomputable section
namespace RenewableSelfRevision.HistoricalDynamics.Shared
open Set Filter Topology MeasureTheory ProbabilityTheory Real

/-- Prefix products in forward temporal order. -/
def products : List ℝ → List ℝ
  | [] => [1]
  | m::l => 1::(products l).map (fun x => m*x)

def sumInv (l : List ℝ) := (l.map Inv.inv).sum

def reaches : List ℝ → ℝ
  | [] => 1
  | m::l => m*reaches l/(1+m*reaches l)

theorem sumScale (m : ℝ) (l : List ℝ) :
    sumInv (l.map fun x => m*x) = m⁻¹ * sumInv l := by
  induction l with
  | nil => simp [sumInv]
  | cons a t ih =>
    rw [List.map_cons]
    have h (x : ℝ) (l : List ℝ) : sumInv (x::l) = x⁻¹ + sumInv l := by simp [sumInv]
    rw [h,h,ih,mul_add,mul_inv]

theorem exactLaw (l : List ℝ) (h : ∀ x ∈ l, 0 < x) :
    0 < reaches l ∧ (reaches l)⁻¹ = sumInv (products l) := by
  induction l with
  | nil => simp [reaches,sumInv,products]
  | cons m l ih =>
    obtain ⟨hp,he⟩ := ih (fun x hx => h _ (List.mem_cons_of_mem _ hx))
    have hm := h m (List.mem_cons_self ..)
    rw [reaches,products]
    refine ⟨by positivity,?_⟩
    rw [show ∀ l, sumInv (1::l) = 1+sumInv l by intro t; simp [sumInv],sumScale,← he]
    field_simp
    ring

theorem finiteSpread {l : List ℝ} {a : ℝ} (ha : 0 < a) (hm : ∀ x ∈ l, a ≤ x) :
    sumInv l ≤ l.length * a⁻¹ ∧ (a ∈ l → a⁻¹ ≤ sumInv l) ∧ 0 ≤ sumInv l := by
  induction l with
  | nil => simp [sumInv]
  | cons m l ih =>
    have h := hm m (List.mem_cons_self ..)
    obtain ⟨hu,hl,h0⟩ := ih (fun x hx => hm _ (List.mem_cons_of_mem _ hx))
    have hp := inv_nonneg.mpr (ha.le.trans h)
    rw [show sumInv (m::l) = m⁻¹ + sumInv l by simp [sumInv],List.length_cons,Nat.cast_succ]
    refine ⟨by linarith [inv_anti₀ ha h],?_,add_nonneg hp h0⟩
    intro hg
    rcases List.mem_cons.mp hg with e | e
    · subst m; linarith
    linarith [hl e]

theorem positiveDrift (M : ℕ → ℝ) (hp : ∀ n, 0 < M n) {μ : ℝ} (hμ : 0 < μ)
    (h : Tendsto (fun n => log (M n) / (n:ℝ)) atTop (𝓝 μ)) :
    Summable (fun n => (M n)⁻¹) := by
  have hh := summable_geometric_of_lt_one (exp_pos (-μ/2)).le
    (exp_lt_one_iff.mpr (show -μ/2 < 0 by linarith))
  refine Summable.of_norm_bounded_eventually hh ?_
  rw [Nat.cofinite_eq_atTop]
  filter_upwards [h.eventually (lt_mem_nhds (show μ/2 < μ by linarith)),
    eventually_gt_atTop 0] with n hn hn'
  have hg := (lt_div_iff₀ (show 0 < (n:ℝ) by exact_mod_cast hn')).mp hn
  rw [Real.norm_eq_abs,abs_of_pos (inv_pos.mpr (hp _)),← exp_nat_mul,
    ← exp_log (hp n), ← exp_neg]
  exact exp_le_exp.mpr (by linarith)

theorem mixture {m t : ℝ} (hm : 0 < m) (ht : 0 < t) {s : ℝ} (hs : s ≤ 1) :
    (t/m)/(t/m+t*(1-s)) = 1/(1+m*(1-s)) := by
  have hd : 0 ≤ 1-s := by linarith
  have h1 : 0 < t/m+t*(1-s) := by positivity
  have h2 : 0 < 1+m*(1-s) := by positivity
  field_simp

end RenewableSelfRevision.HistoricalDynamics.Shared
