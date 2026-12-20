import RenewableSelfRevision.Ensemble.Force
import RenewableSelfRevision.Supply.Entropy

open Finset Real
open scoped Classical
noncomputable section
namespace RenewableSelfRevision.Ensemble.Grip
open Entry

theorem log_tangent {κ z Z : ℝ} (hz : 0 < κ*z) (hZ : 0 < κ*Z) :
    log (1-exp (-(κ*Z))) ≤ log (1-exp (-(κ*z))) +
      κ*exp (-(κ*z))/(1-exp (-(κ*z)))*(Z-z) := by
  have ha := sub_pos.mpr (exp_lt_one_iff.mpr (neg_lt_zero.mpr hZ))
  have hb := sub_pos.mpr (exp_lt_one_iff.mpr (neg_lt_zero.mpr hz))
  have h := log_le_sub_one_of_pos (div_pos ha hb)
  rw [log_div ha.ne' hb.ne'] at h
  have he := tangent κ Z z
  rw [div_mul_eq_mul_div]
  apply le_trans ((sub_le_iff_le_add'.mp h))
  gcongr
  field_simp
  linarith

variable {S E : Type*} [Fintype E] [Fintype S] (G : Graph S E)
  (p : E → ℝ)
def prior (x : E → ℝ) := ∑ e, x e * (log (p e)-log (G.prob x e))

theorem prior_max {x : E → ℝ} (hx : Graph.Simplex x) {U : ℝ} (hU : 0 < U)
    (hp : ∀ e, 0 < p e) (hr : ∀ i, G.out p i ≤ U) : prior G p x ≤ log U := by
  have hq (e : E) := div_pos (hp e) hU
  have he (i : S) : G.out (fun e => p e/U) i ≤ 1 := by
    convert (div_le_one hU).mpr (hr i) using 1
    unfold Graph.out
    simp [sum_div,ite_div]
  have h := Supply.log_cost hx.1 (fun e => (hq e).le) (fun e _ => hq e) he
  rw [Graph.entropy,←G.objective_eq x hx.1,Graph.objective] at h
  have hs : ∑ e, x e * log U = log U := by rw [←sum_mul,hx.2,one_mul]
  simp only [Graph.score,log_div (hp _).ne' hU.ne',mul_sub,sum_sub_distrib] at h
  simp only [prior,mul_sub,sum_sub_distrib]
  linarith

variable [Nonempty S] (h : G.Irreducible) (o : S) (Q : Finset E)
  {κ τ : ℝ} (Z D : E → ℝ)
def retained (κ τ : ℝ) (Z D : E → ℝ) (e : E) :=
    hold κ (Z e) τ (D e)
def cost (κ τ : ℝ) (Z D : E → ℝ) (e : E) := log (1-exp (-(κ*Z e))) - τ*D e
theorem decomposition (hp : ∀ e, 0 < p e)
    (hs : ∀ e, G.p e = p e * (if e ∈ Q then retained κ τ Z D e else 1))
    (hZ : ∀ e ∈ Q, 0 < κ*Z e) :
    let x := G.edgeFlow 0 h o
    log (G.block 0 h).eigen.root = prior G p x + ∑ e ∈ Q, x e * cost κ τ Z D e := by
  let x := G.edgeFlow 0 h o
  have he : log (G.block 0 h).eigen.root = G.objective x := by
    rw [G.objective_eq x (G.flow 0 h o).simplex.1]
    simpa [x,Graph.entropy] using (G.attaining 0 h o).symm
  dsimp only
  rw [he,Graph.objective,prior,
    show Q = univ.filter (· ∈ Q) from by ext; simp, sum_filter,←sum_add_distrib]
  apply sum_congr rfl
  intro e _
  rw [Graph.score,hs]
  by_cases hh : e ∈ Q
  · have hh' := sub_pos.mpr (exp_lt_one_iff.mpr (neg_lt_zero.mpr (hZ e hh)))
    simp only [if_pos hh,retained,hold,log_mul (hp e).ne' (mul_pos hh' (exp_pos _)).ne',
      log_mul hh'.ne' (exp_pos _).ne',log_exp,cost,x]
    ring
  · simp [hh,x]

omit [Fintype E] in
theorem mean_pos {x : E → ℝ} (hx : ∀ e, 0 ≤ x e)
    (hZ : ∀ e ∈ Q, 0 < κ*Z e) {φ : ℝ} (hw : ∑ e ∈ Q, x e = φ) (hφ : 0 < φ)
    {z : ℝ} (hz : (∑ e ∈ Q, x e * Z e)/φ = z) : 0 < κ*z := by
    rw [←hz,←mul_div_assoc,mul_sum]
    apply div_pos _ hφ
    have hu := sum_pos_iff_of_nonneg (s:=Q) (fun e _ => hx e)
    obtain ⟨e,he,h⟩ := hu.mp (hw ▸ hφ)
    apply sum_pos'
    · intro a ha
      rw [mul_left_comm]
      exact mul_nonneg (hx a) (hZ a ha).le
    · exact ⟨e,he,by rw [mul_left_comm]; exact mul_pos h (hZ e he)⟩

omit [Fintype E] in
theorem average_cap {x : E → ℝ} (hx : ∀ e, 0 ≤ x e)
    (hZ : ∀ e ∈ Q, 0 < κ*Z e) {φ : ℝ} (hw : ∑ e ∈ Q, x e = φ) (hφ : 0 < φ)
    {z d : ℝ} (hz : (∑ e ∈ Q, x e * Z e)/φ = z) (hd : (∑ e ∈ Q, x e * D e)/φ = d) :
    ∑ e ∈ Q, x e * cost κ τ Z D e ≤ φ*(log (1-exp (-(κ*z)))-τ*d) := by
  have he : 0 < κ*z := by
    exact mean_pos Q Z hx hZ hw hφ hz
  let c := κ*exp (-(κ*z))/(1-exp (-(κ*z)))
  refine (sum_le_sum (g:=fun e => x e*log (1-exp (-(κ*z))) +
      c*(x e * Z e-x e*z)-τ*(x e * D e)) (s:=Q) ?_).trans_eq ?_
  · intro e h
    have hu := mul_le_mul_of_nonneg_left (log_tangent he (hZ e h)) (hx e)
    unfold c cost
    linarith
  rw [sum_sub_distrib,sum_add_distrib,←sum_mul,←mul_sum,←mul_sum,sum_sub_distrib,←sum_mul,
      hw,(div_eq_iff hφ.ne').mp hz,(div_eq_iff hφ.ne').mp hd]
  ring

theorem mandatory (hp : ∀ e, 0 < p e)
    (hs : ∀ e, G.p e = p e * (if e ∈ Q then retained κ τ Z D e else 1))
    (hZ : ∀ e ∈ Q, 0 < κ*Z e) {U : ℝ} (hU : 0 < U)
    (hr : ∀ i, G.out p i ≤ U)
    {φ : ℝ} (hw : ∑ e ∈ Q, G.edgeFlow 0 h o e = φ) (hφ : 0 < φ)
    {z d : ℝ} (hz : (∑ e ∈ Q, G.edgeFlow 0 h o e * Z e)/φ = z)
    (hd : (∑ e ∈ Q, G.edgeFlow 0 h o e * D e)/φ = d) :
    let R := exp (τ*d)*((G.block 0 h).eigen.root/U)^(1/φ)
    R ≤ 1-exp (-(κ*z)) ∧ R < 1 := by
  have he := (G.flow 0 h o).simplex
  have hu := add_le_add (prior_max G p he hU hp hr) (average_cap Q (τ:=τ) Z D he.1 hZ hw hφ hz hd)
  rw [←decomposition G p h o Q Z D hp hs hZ] at hu
  have hz' : 0 < κ*z := by
    exact mean_pos Q Z he.1 hZ hw hφ hz
  suffices hi : exp (τ*d)*((G.block 0 h).eigen.root/U)^(1/φ) ≤ 1-exp (-(κ*z)) from
    ⟨hi,hi.trans_lt (sub_lt_self _ (exp_pos _))⟩
  have hr' := (G.block 0 h).eigen.pos
  rw [rpow_def_of_pos (div_pos hr' hU),←exp_add,
    ←le_log_iff_exp_le (sub_pos.mpr (exp_lt_one_iff.mpr (neg_lt_zero.mpr hz'))),
    log_div hr'.ne' hU.ne', ←mul_div_assoc,mul_one,←le_sub_iff_add_le',div_le_iff₀ hφ]
  linarith

end RenewableSelfRevision.Ensemble.Grip
