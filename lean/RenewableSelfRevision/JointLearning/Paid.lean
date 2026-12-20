import RenewableSelfRevision.Latches.Weights

noncomputable section
namespace RenewableSelfRevision.JointLearning
open Filter Topology Set Real Finset
open scoped Classical
open RenewableSelfRevision.Learning

theorem paid_gap {x y X Y c e : ℝ} (h : |x-y| ≤ e) (hX : |X-x| ≤ c)
    (hY : |Y-y| ≤ c) : |X-Y| ≤ e + 2*c := by
  rw [abs_le]
  constructor <;> linarith [(abs_le.mp h).1,(abs_le.mp h).2,
    (abs_le.mp hX).1,(abs_le.mp hX).2,(abs_le.mp hY).1,(abs_le.mp hY).2]

theorem complete {v a b A B J K : Fin 4 → ℝ} {S T sa sb cf cs ef es q j e : ℝ}
    (hA : ∀ i, |A i - a i| ≤ cf) (hB : ∀ i, |B i - b i| ≤ cf)
    (hS : |S-sa| ≤ cs) (hT : |T-sb| ≤ cs) (hU : S ∈ Set.Icc 0 1)
    (hF : ∀ i, |a i - b i| ≤ ef) (hV : |sa-sb| ≤ es)
    (hm : q ≤ ∑ i, shortfall v B i) (hq : 0 < q)
    (he : 4*(ef + 2*cf) < q/2)
    (hK : ∀ i, |K i-J i| ≤ e) (hJ : ∀ i, |J i| ≤ j) :
    let w := weights (1-S) (shortfall v A)
    let z := weights (1-T) (shortfall v B)
    let dq := 4*(ef + 2*cf)
    let du := es + 2*cs
    q/2 < ∑ i, shortfall v A i ∧
    (∑ i, |w i - z i|) ≤ du + 4*dq/q ∧
    |gradient w K - gradient z J| ≤ e + j*(du + 4*dq/q) := by
  have h (i : Fin 4) : |shortfall v A i - shortfall v B i| ≤ ef+2*cf := by
    apply Latches.clip
    rw [sub_sub_sub_cancel_left,abs_sub_comm]
    exact paid_gap (hF i) (hA i) (hB i)
  have hδ : ∑ i, |shortfall v A i - shortfall v B i| ≤ 4*(ef+2*cf) := by
    simpa only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat]
      using sum_le_sum (s:=univ) (fun i _ => h i)
  have hu : |(1-S)-(1-T)| ≤ es+2*cs := by
    rw [sub_sub_sub_cancel_left,abs_sub_comm]
    exact paid_gap hV hS hT
  have ht : q/2 < ∑ i, shortfall v A i := by
    have hh := (abs_sum_le_sum_abs ..).trans hδ
    rw [sum_sub_distrib] at hh
    linarith [(abs_le.mp hh).1]
  have h0 := (half_pos hq).trans ht
  have h1 := hq.trans_le hm
  have hn := sub_nonneg.mpr hU.2
  have ho : 1-S ≤ 1 := sub_le_self _ hU.1
  have ha (i : Fin 4) : 0 ≤ shortfall v A i := le_max_left ..
  have hb (i : Fin 4) : 0 ≤ shortfall v B i := le_max_left ..
  have hδ' : 2*(4*(ef+2*cf))/(∑ i, shortfall v A i) ≤ 4*(4*(ef+2*cf))/q := by
    have hn' := (sum_nonneg (fun _ _ => abs_nonneg _)).trans hδ
    exact (div_le_div_of_nonneg_left (mul_nonneg (by norm_num) hn')
      (half_pos hq) ht.le).trans_eq (by ring)
  have hj := (abs_nonneg _).trans (hJ 0)
  have hk := (abs_nonneg _).trans (hK 0)
  dsimp only
  exact ⟨ht,(normalized_error hb h0 h1 hn ho hu hδ).trans (by gcongr),
    (recomputed_gradient ha hb h0 h1 hn ho hu hδ hk hj hK hJ).trans (by gcongr)⟩

theorem robust_gap {x y a b g e s : ℝ} (h : g ≤ s*(x-y)) (hs : |s|=1)
    (ha : |a-x| ≤ e) (hb : |b-y| ≤ e) (he : 2*e < g/2) : g/2 < s*(a-b) := by
  have ht : |s*((x-y)-(a-b))| ≤ 2*e := by
    rw [abs_mul,hs,one_mul,show x-y-(a-b)=(b-y)-(a-x) by ring,two_mul]
    exact (abs_sub ..).trans (add_le_add hb ha)
  rw [mul_sub] at ht
  linarith [(abs_le.mp ht).2]

theorem robust_sign {x y a e d g s : ℝ} (h : g ≤ s*x) (hs : |s|=1)
    (ha : |a-y| ≤ d) (hb : |y-x| ≤ e) (he : e+d < g/2) : g/2 < s*a := by
  have ht : |s*(x-a)| ≤ d+e := by
    rw [abs_mul,hs,one_mul,abs_sub_comm]
    exact (abs_sub_le _ y _).trans (add_le_add ha hb)
  rw [mul_sub] at ht
  linarith [(abs_le.mp ht).2]



def tests (D B G p q J g m x : ℝ) :=
  let ε := x*B*D
  let δ := x*B*G*D^2
  let f := 8*ε/p + 2*x
  let u := 4*ε/p + 2*x
  let j := 8*δ/p + 24*(G*D)*ε/p^2
  x*D < p/2 ∧ ε < p/2 ∧ 4*f < q/2 ∧ 2*max f u < g/2 ∧
  j + J*(u + 4*(4*f)/q) + x < m/2

theorem tests_near {D B G p q J g m : ℝ} (hp : 0 < p) (hq : 0 < q)
    (hg : 0 < g) (hm : 0 < m) : ∀ᶠ x in 𝓝 (0:ℝ), tests D B G p q J g m x := by
  unfold tests
  dsimp only
  refine Filter.Eventually.and ?_ (Filter.Eventually.and ?_
    (Filter.Eventually.and ?_ (Filter.Eventually.and ?_ ?_))) <;>
    exact (show ContinuousAt _ (0:ℝ) from by fun_prop).eventually_lt
      continuousAt_const (by simp;assumption)

theorem common_radius {I : Type*} [Finite I] {F : I → ℝ → Prop}
    (h : ∀ i, ∀ᶠ x in 𝓝 (0:ℝ), F i x) :
    ∃ r : ℝ, 0 < r ∧ ∀ x ∈ Set.Icc (0:ℝ) r, ∀ i, F i x := by
  obtain ⟨r,hr,hb⟩ := Metric.eventually_nhds_iff.mp
    (Filter.eventually_all.mpr h : ∀ᶠ x in 𝓝 (0:ℝ), ∀ i, F i x)
  refine ⟨r/2,half_pos hr,fun x hx => hb ?_⟩
  rw [Real.dist_eq,sub_zero,abs_of_nonneg hx.1]
  exact hx.2.trans_lt (half_lt_self hr)


end RenewableSelfRevision.JointLearning

